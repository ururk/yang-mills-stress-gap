import SliceKernel
import SliceWilson
import SliceAffinity
import SliceInfo

/-! The pressure comparison measures dependence between two opposite
slices at the original coupling. -/
noncomputable section
namespace Slice
open MeasureTheory Pressure
open YangMills (GaugeGroup)
open Seam (step)
open scoped WilsonCut

theorem logs {q : ℝ} (h : 0 < q) :
    1-q ≤ -Real.log q ∧ -Real.log q ≤ (1-q)/q := by
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at he
  rw [sub_div,one_div, div_self h.ne']
  exact ⟨by linarith only [Real.log_le_sub_one_of_pos h],he⟩

theorem affinity_scalar {a q : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (h : a^4 ≤ q) (h' : q ≤ a) :
    1-a ≤ 1-q ∧ 1-q ≤ 4*(1-a) := by
  have _ := sub_nonneg.mpr hu
  have hp : 0 ≤ (1-a)^2 * (a^2 + 2*a + 3) := by positivity
  exact ⟨by linarith only [h'],by linarith only [hp,h]⟩

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)
    (h : ℕ+) (i : Fin 4)

def information := info (prior μ h i) (amplitude μ β h i)

variable [μ.IsHaarMeasure]

theorem state : State (prior μ h i) (amplitude μ β h i) :=
  wave_state _ (kernel_symm μ β h i) (kernel_pos μ β h i) (small_pos μ β h i)

theorem identity :
    2 * Rect.logZ μ β h (step 2 i) - Rect.logZ μ β h (doubleAt (step 2 i) i) =
      -Real.log (ratio μ β h i) := by
  unfold Rect.logZ ratio amplitude
  rw [small_box,large_box, wave_purity _ (kernel_symm μ β h i)
    (kernel_pos μ β h i) (small_pos μ β h i),
    Real.log_div (large_pos μ β h i).ne' (pow_pos (small_pos μ β h i) 2).ne', Real.log_pow]
  push_cast
  ring

theorem axis_comparison :
    -Real.log (score μ β h i) ≤ -Real.log (ratio μ β h i) ∧
    -Real.log (ratio μ β h i) ≤ -4 * Real.log (score μ β h i) := by
  have hv := state μ β h i
  obtain ⟨_,_,hlo,hhi⟩ := sandwich hv
  have hp := pow_pos (affinity_pos hv) 4
  refine ⟨neg_le_neg (Real.log_le_log (hp.trans_le hlo) hhi),?_⟩
  have he := Real.log_le_log hp hlo
  rw [Real.log_pow] at he
  push_cast at he
  unfold score ratio
  linarith only [he]

theorem axis_info : -Real.log (ratio μ β h i) ≤ 2 * information μ β h i := by
  apply (axis_comparison μ β h i).2.trans
  unfold score information
  linarith only [log_affinity (state μ β h i)]

theorem pressure {D : ℝ} (hu : ∀ i, -Real.log (ratio μ β h i) ≤ D) :
    Physical.drop μ β (2*h.val) ≤ 15*D := by
  rw [← Physical.scale_test μ β h (by decide : 2 ≤ 2)]
  exact Seam.telescope _ 2 D fun i => (identity μ β h i).trans_le (hu i)

theorem info_test (hi : ∀ i, information μ β h i ≤ 1/30000) :
    Physical.drop μ β (2*h.val) ≤ 1/1000 := by
  apply (pressure μ β h (D:=2*(1/30000)) fun i =>
    (axis_info μ β h i).trans (mul_le_mul_of_nonneg_left (hi i) (by norm_num))).trans
  norm_num

theorem affinity_test (ha : ∀ i, 1 - score μ β h i ≤ 1/60001) :
    Physical.drop μ β (2*h.val) ≤ 1/1000 := by
  apply (pressure μ β h (D:=1/15000) ?_).trans (by norm_num)
  intro j
  apply (axis_comparison μ β h j).2.trans
  have hp : 0 < score μ β h j := affinity_pos (state μ β h j)
  have he := (logs hp).2
  have hk : (1 - score μ β h j) / score μ β h j ≤ 1/60000 := by
    rw [div_le_iff₀ hp]
    linarith only [ha j]
  linarith only [he,hk]

end Slice
