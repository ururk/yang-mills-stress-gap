import Mathlib

/-! A quantitative first-moment bound from the shifted odd-moment test. -/

namespace PhaseChoice.Ratio
open MeasureTheory

theorem sign_loss {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} {k : ℕ} {y : ℝ}
    (hi : Integrable f μ) (hp : Integrable (fun x => (1 - f x)^k) μ)
    (hk : Odd k) (hy : 0 ≤ y) (hky : (k : ℝ)*y ≤ 1)
    (hb : ∀ x, -y ≤ f x ∧ f x ≤ 1) (ht : 1 ≤ ∫ x, (1 - f x)^k ∂μ) :
    (∫ x, f x ∂μ) ≤ Real.exp 1 * ((k : ℝ)*y) := by
  let t := (k : ℝ) * y
  have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hy
  have he : Real.exp t ≤ 1 + Real.exp 1 * t := by
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg t) (Real.exp_pos t).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith only [h, mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hky : Real.exp t ≤ _) ht0]
  have hx (x : X) : f x + (1 - f x)^k ≤ 1 + Real.exp 1 * t := by
    have hn := sub_nonneg.mpr (hb x).2
    rcases le_total 0 (f x) with h|h
    · have hu := pow_le_of_le_one hn (sub_le_self 1 h) hk.pos.ne'
      linarith only [hu, mul_nonneg (Real.exp_pos 1).le ht0]
    have hu : 1 - f x ≤ Real.exp y := by linarith only [(hb x).1, Real.add_one_le_exp y]
    have hpow := pow_le_pow_left₀ hn hu k
    rw [← Real.exp_nat_mul] at hpow
    exact (add_le_of_nonpos_left h).trans (hpow.trans he)
  have h : (∫ x, f x + (1 - f x)^k ∂μ) ≤ ∫ _ : X, 1 + Real.exp 1 * t ∂μ :=
    integral_mono (hi.add hp) (integrable_const _) hx
  rw [integral_add hi hp, integral_const, probReal_univ, one_smul] at h
  change (∫ x, f x ∂μ) ≤ Real.exp 1 * t
  linarith only [ht, h]

end PhaseChoice.Ratio
