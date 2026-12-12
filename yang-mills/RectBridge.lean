import RectSize
import RectBuffer
import RectDensity
import PressureTrace

/-! The same positive transfer kernel computes every extension of
one side. The strip width, coupling, and all transverse sides stay fixed. -/
noncomputable section
namespace Rect
open YangMills (GaugeGroup Axis timeAxis)
open Pressure MeasureTheory Thermal
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) (d : ℕ+) {x y : Box} {i : Axis}

def axisKernel (l : Size) :=
  strip (prior g l μ) (boltz g l d.val β) 1

omit [μ.IsHaarMeasure] in
lemma axis_pos (l : Size) : Positive (axisKernel μ β d l) := strip_pos _ _

theorem represent (hx : cube 2 ≤ x) (h : x ≤ y) (he : Along x y i) :
    normalizer μ (sizes d y) β =
    partition (prior g (oriented d x i) μ) (axisKernel μ β d (oriented d x i)) (y i) := by
  have hn : 2 ≤ y i := (hx.trans h) i
  have _ : NeZero (y i) := ⟨by omega⟩
  have hlt : d.val < (oriented d x i timeAxis).val := by
    rw [length_eq d hx]
    have hi : 2 ≤ x i := hx i
    exact lt_mul_of_one_lt_left d.property (by omega)
  rw [normalizer_perm μ (sizes d y) β (Equiv.swap timeAxis i)]
  change normalizer μ (oriented d y i) β = _
  rw [← partition_eq μ d.val d.property (length_eq d (hx.trans h) i) hn β]
  exact partition_extend μ (sizes_mono d h i) (oriented_space d he) hlt β _ (by omega)

theorem monotone_axis (hx : cube 2 ≤ x) (h : x ≤ y) (he : Along x y i) :
    logZ μ β d y * x i ≤ logZ μ β d x * y i := by
  have eZ := represent μ β d hx (le_refl _) (i := i) (fun _ _ => rfl)
  have eY := represent μ β d hx h he
  have hz := positive μ β (sizes d x)
  have hy := positive μ β (sizes d y)
  unfold logZ
  rw [eZ] at hz ⊢
  rw [eY] at hy ⊢
  exact axis_mono _ (axis_pos μ β d _) (lt_of_lt_of_le (by decide : 0 < 2) (hx i)) (h i) hz hy

theorem square_axis (hx : cube 2 ≤ x) (i : Axis)
    (hs : 2 * logZ μ β d x - logZ μ β d (doubleAt x i) ≤ 1/10) :
    2 * logZ μ β d (doubleAt x i) - logZ μ β d (doubleAt (doubleAt x i) i) ≤
      (2 * logZ μ β d x - logZ μ β d (doubleAt x i))^2 := by
  have eZ := represent μ β d hx (le_refl _) (i := i) (fun _ _ => rfl)
  have eY := represent μ β d hx (grow x i) (along_double _ _)
  have eU := represent μ β d hx ((grow x i).trans (grow _ i)) (i:=i)
    (fun j hj => (along_double x i j hj).trans (along_double _ i j hj))
  rw [show doubleAt x i i = 2 * x i by simp [doubleAt]] at eY
  rw [show doubleAt (doubleAt x i) i i = 4*x i by simp [doubleAt]; omega] at eU
  have hz := positive μ β (sizes d x)
  have hy := positive μ β (sizes d (doubleAt x i))
  have hu := positive μ β (sizes d (doubleAt (doubleAt x i) i))
  unfold logZ at hs ⊢
  rw [eZ] at hz hs ⊢
  rw [eY] at hy hs ⊢
  rw [eU] at hu ⊢
  exact axis_square _ (axis_pos μ β d _) (lt_of_lt_of_le (by decide : 0 < 2) (hx i)) hz hy hu hs

theorem pressure_law : Law (normalized (logZ μ β d)) := by
  refine of_axes _ (fun _ hx h he => monotone_axis μ β d hx h he) ?_
  intro x i hx hs
  apply (square_axis μ β d hx i hs).trans
  exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

end Rect
