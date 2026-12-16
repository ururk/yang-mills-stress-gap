import Mathlib

/-! A polynomial allowance for the number of states at logarithmic
time still permits a fixed exponential rate in the physical time. -/
namespace Count
open Filter
open scoped Topology

theorem powers {α b c : ℝ} (ha : 0 ≤ α) (hb : 2*α < b) (hc : 0 < c) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ H : ℕ in atTop, 0 < err H ∧ ∀ t : ℕ, (t:ℝ) ≤ c*Real.log H →
        2*t ≤ H ∧ (H:ℝ)^α * q^(H-2*t) ≤ (err H)^2 ∧
        8*((H:ℝ)^α)^2 * (H:ℝ)^(-b) < (err H * q^(4*t))^2 := by
  let δ := (b - 2*α)/16
  let m := δ/c
  have hd : 0 < δ := div_pos (sub_pos.mpr hb) (by norm_num)
  have hm : 0 < m := div_pos hd hc
  have hmc : m*c = δ := div_mul_cancel₀ δ hc.ne'
  have hcast : Tendsto (fun H : ℕ => (H:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hr : Tendsto (fun H : ℕ => (α+4*δ) * Real.log (H:ℝ) / H) atTop (𝓝 0) := by
    have hu : Tendsto (fun H : ℕ => Real.log (H:ℝ) / H) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hcast
    simpa only [← mul_div_assoc,mul_zero] using hu.const_mul (α+4*δ)
  refine ⟨Real.exp (-m),Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hm),
    fun H => Real.exp (-(Real.log (H:ℝ)*δ)),?_,?_⟩
  · exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hl.atTop_mul_const hd))
  filter_upwards [hcast.eventually (eventually_ge_atTop 1),
    hr.eventually (gt_mem_nhds hm),
    (hl.atTop_mul_const (show 0 < 6*δ by positivity)).eventually
      (eventually_gt_atTop (Real.log 8))] with H hH hr' h8
  change 1 ≤ (H:ℝ) at hH
  change Real.log 8 < Real.log (H:ℝ) * (6*δ) at h8
  have hp := zero_lt_one.trans_le hH
  have hh : (α+4*δ) * Real.log (H:ℝ) < m*H := (div_lt_iff₀ hp).mp hr'
  refine ⟨Real.exp_pos _,?_⟩
  intro t ht
  have hs : m*t ≤ δ * Real.log (H:ℝ) := by
    simpa only [← mul_assoc,hmc] using mul_le_mul_of_nonneg_left ht hm.le
  have ht' : 2*t ≤ H := by
    have ht'' : (2:ℝ)*t ≤ H := by
      apply le_of_mul_le_mul_left _ hm
      linarith only [hh,hs,mul_nonneg (show 0 ≤ α+2*δ by positivity) (Real.log_nonneg hH)]
    exact_mod_cast ht''
  refine ⟨ht',?_,?_⟩
  · rw [Real.rpow_def_of_pos hp, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add,Real.exp_le_exp,Nat.cast_sub ht']
    push_cast
    linarith only [hh,hs]
  rw [Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,← Real.exp_nat_mul,
    ← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul]
  conv_lhs => lhs; lhs; rw [← Real.exp_log (by norm_num : (0:ℝ) < 8)]
  rw [← Real.exp_add,← Real.exp_add,Real.exp_lt_exp]
  push_cast
  have hb' : b = 2*α + 16*δ := by unfold δ; ring
  rw [hb']
  linarith only [h8,hs]

end Count
