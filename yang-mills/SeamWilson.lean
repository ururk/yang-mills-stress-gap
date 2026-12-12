import SeamBound
import SeamCube
import SeamPositive
import SeamCovariance
import ScaleWindow

/-! Four measurements of opposite cuts, each on its own periodic
Wilson transfer loop, give a sufficient pressure estimate. -/
noncomputable section
namespace Seam
open Thermal YangMills MeasureTheory Pressure Physical Filter
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)

/-- All lengths are in lattice units. The side being doubled starts
at 4h sites, or 2h transfers of width two. -/
def box (h : ℕ) (i : Fin 4) := Rect.oriented 1 (step (2*h) i) i

def loss (h : ℕ) (i : Fin 4) :=
  interaction (Rect.prior g (box h i) μ) (Rect.axisKernel μ β 1 (box h i)) h

def relative (h : ℕ) (i : Fin 4) :=
  ratio (Rect.prior g (box h i) μ) (Rect.axisKernel μ β 1 (box h i)) h

variable [μ.IsHaarMeasure]

theorem closed_pos {h : ℕ} (hh : 0 < h) (i : Fin 4) :
    0 < partition (Rect.prior g (box h i) μ) (Rect.axisKernel μ β 1 (box h i)) (2*h) := by
  have ht : cube 2 ≤ step (2*h) i :=
    le_trans (fun _ => show 2 ≤ 2*h by omega) (step_ge _ _)
  have hz := Rect.positive μ β (Rect.sizes 1 (step (2*h) i))
  rw [Rect.represent μ β 1 ht (le_refl _) (i:=i) (fun _ _ => rfl), step_current] at hz
  exact hz

theorem compare {h : ℕ} (hh : 0 < h) (i : Fin 4) :
    loss μ β h i ≤ relative μ β h i :=
  interaction_le_ratio _ (Rect.axis_pos μ β 1 _) (closed_pos μ β hh i)
    (opened_pos μ β 1 _ _) (opened_pos μ β 1 _ _)

theorem axis {h : ℕ} (hh : 0 < h) (i : Fin 4) :
    2 * Rect.logZ μ β 1 (step (2*h) i) -
      Rect.logZ μ β 1 (doubleAt (step (2*h) i) i) ≤ 2 * loss μ β h i := by
  have ht : cube 2 ≤ step (2*h) i :=
    le_trans (fun _ => show 2 ≤ 2*h by omega) (step_ge _ _)
  have he := Rect.represent μ β 1 ht (le_refl _) (i:=i) (fun _ _ => rfl)
  have hd := Rect.represent μ β 1 ht (grow _ i) (along_double _ _)
  rw [step_current] at he
  rw [show doubleAt (step (2*h) i) i i = 2*(2*h) by simp [doubleAt,step_current]] at hd
  have hy := Rect.positive μ β (Rect.sizes 1 (doubleAt (step (2*h) i) i))
  rw [hd] at hy
  unfold Rect.logZ
  rw [he,hd]
  exact interaction_bound _ (Rect.axis_pos μ β 1 _) hh hy
    (opened_pos μ β 1 _ _) (opened_pos μ β 1 _ _)

theorem pressure {h : ℕ} (hh : 0 < h) {D : ℝ} (hc : ∀ i, loss μ β h i ≤ D) :
    Physical.drop μ β (2*h) ≤ 30 * D := by
  apply (telescope (Rect.logZ μ β 1) (2*h) (2*D) (fun i =>
    (axis μ β hh i).trans (mul_le_mul_of_nonneg_left (hc i) (by norm_num)))).trans
  linarith

theorem seed {h : ℕ} (hh : 0 < h) (hc : ∀ i, relative μ β h i ≤ 1/30000) :
    Physical.drop μ β (2*h) ≤ 1/1000 :=
  (pressure μ β hh (fun i => (compare μ β hh i).trans (hc i))).trans (by norm_num)

end Seam
