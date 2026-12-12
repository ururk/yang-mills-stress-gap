import Mathlib

open Filter

namespace Probe

/-- A fixed exponential loss in the coefficient cannot cancel quadratic exponential growth. -/
theorem quadratic_dominates (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ => (c * Real.exp (-(n : ℝ) * k)) ^ 2 *
      Real.exp ((n : ℝ)^2 * a)) atTop atTop := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdom : Tendsto (fun n : ℕ => -(n : ℝ) * k + -(n : ℝ) * k + (n : ℝ)^2 * a)
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hcast
    filter_upwards [hcast.eventually (eventually_ge_atTop ((1 + 2 * (k : ℝ)) / a))] with n hn
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp hn)
      (show 0 ≤ (n : ℝ) by positivity)
    linarith only [hmul]
  refine ((Real.tendsto_exp_atTop.comp hdom).const_mul_atTop (pow_pos hc 2)).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, Real.exp_add]
  ring

end Probe
