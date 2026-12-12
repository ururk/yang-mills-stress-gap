import SliceBase

/-! Choose the transfer width so the original box has two steps.
All distributions in this file are defined at the original coupling. -/
noncomputable section
namespace Slice
open Thermal Pressure Seam MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut ComplexOrder

def shape (h : ℕ+) (i : Fin 4) := Rect.oriented h (step 2 i) i

theorem shape_time (h : ℕ+) (i : Fin 4) :
    (shape h i timeAxis).val = 2*2*h.val := by
  unfold shape
  rw [Rect.length_eq h (step_ge 2 i),step_current]

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)
    (h : ℕ+) (i : Fin 4)

abbrev prior := Rect.prior g (shape h i) μ
abbrev kernel := Rect.axisKernel μ β h (shape h i)
def amplitude := wave (prior μ h i) (kernel μ β h i)
def score := affinity (prior μ h i) (amplitude μ β h i)
def ratio := purity (prior μ h i) (amplitude μ β h i)

theorem kernel_symm : Symmetric (kernel μ β h i) :=
  strip_symm (prior μ h i) (Rect.boltz g (shape h i) h.val β) 1
    (fun _ _ _ => by simp)

theorem kernel_pos (x y : Rect.Configuration g (shape h i)) :
    0 < kernel μ β h i (x,y) := axis_strict μ β h _ x y

variable [μ.IsHaarMeasure]

theorem small_box : Rect.normalizer μ (Rect.sizes h (step 2 i)) β =
    partition (prior μ h i) (kernel μ β h i) 2 := by
  have he := Rect.represent μ β h (step_ge 2 i) (le_refl _) (i:=i) (fun _ _ => rfl)
  rw [step_current] at he
  exact he

theorem large_box : Rect.normalizer μ (Rect.sizes h (doubleAt (step 2 i) i)) β =
    partition (prior μ h i) (kernel μ β h i) 4 := by
  have he := Rect.represent μ β h (step_ge 2 i) (grow _ i) (along_double _ _)
  rw [show doubleAt (step 2 i) i i = 4 by simp [doubleAt,step_current]] at he
  exact he

theorem small_pos : 0 < partition (prior μ h i) (kernel μ β h i) 2 :=
  (small_box μ β h i) ▸ Rect.positive μ β _

theorem large_pos : 0 < partition (prior μ h i) (kernel μ β h i) 4 :=
  (large_box μ β h i) ▸ Rect.positive μ β _

end Slice
