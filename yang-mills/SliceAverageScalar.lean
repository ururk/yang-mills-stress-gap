import SliceScalar

/-! The logarithmic cost of a ratio of integrals is bounded by the
integral of a quadratic cost of pointwise log ratios. -/
noncomputable section
namespace Slice
open MeasureTheory

theorem log_compare {L R r : ℝ} (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) :
    L * Real.log r + (1-r)*R ≤ (L+R)*(Real.log (L/R))^2 := by
  have hx := div_pos hL hR
  have h := Real.log_le_sub_one_of_pos (div_pos hr hx)
  rw [Real.log_div hr.ne' hx.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_left h hL.le
  have h₂ := mul_le_mul_of_nonneg_left (log_quadratic hx).2 hL.le
  have e₁ : L * (r / (L/R)) = r * R := by field_simp
  have e₂ : L * (L/R)⁻¹ = R := by field_simp
  rw [mul_sub L (r / (L/R)), e₁] at h₁
  rw [mul_add, e₂, ← mul_assoc, mul_add, e₂] at h₂
  linarith only [h₁, h₂]

theorem average_compare {Y : Type} [MeasurableSpace Y] (ν : Measure Y)
    {L R : Y → ℝ} {r : ℝ} (hL : ∀ w, 0 < L w) (hR : ∀ w, 0 < R w) (hr : 0 < r)
    (iL : Integrable L ν) (iR : Integrable R ν)
    (iE : Integrable (fun w => (L w + R w)*(Real.log (L w/R w))^2) ν)
    (he : (∫ w, L w ∂ν) = r * (∫ w, R w ∂ν)) :
    (∫ w, L w ∂ν)*Real.log r - (∫ w, L w ∂ν) + (∫ w, R w ∂ν) ≤
      ∫ w, (L w + R w)*(Real.log (L w/R w))^2 ∂ν := by
  have h : (∫ w, L w * Real.log r + (1-r)*R w ∂ν) ≤
      ∫ w, (L w + R w)*(Real.log (L w/R w))^2 ∂ν :=
    integral_mono ((iL.mul_const _).add (iR.const_mul _)) iE
      (fun w => log_compare (hL w) (hR w) hr)
  rw [integral_add (iL.mul_const _) (iR.const_mul _),
    integral_mul_const, integral_const_mul] at h
  linarith only [h, he]

end Slice
