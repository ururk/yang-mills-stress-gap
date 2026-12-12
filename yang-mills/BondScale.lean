import BondWeight
import OrbitRunning

/-! The plaquette bound decays uniformly on a fixed strong-coupling
interval. Along the running trajectory this particular upper bound
eventually exceeds one at every size. -/
noncomputable section
namespace Bond
open Filter YangMills YangMills.Wilson

def rate (β : ℝ) := 24 * (1 - base β)

def estimate (β : ℝ) (h : ℕ+) := 6 * (8 * (h.val:ℝ))^4 * (rate β)^(2*h.val)

theorem rate_mono : Monotone rate := by
  intro x y h
  unfold rate base
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith only [h])) _) (by norm_num)

theorem range {β : ℝ} (hb : 0 ≤ β) : 0 ≤ rate β := by
  simpa [rate,base] using rate_mono hb

theorem small {b : ℝ} (hb : 0 ≤ b) (hr : rate b < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℕ, ∀ h : ℕ+, H ≤ h.val → ∀ β : ℝ, 0 ≤ β → β ≤ b → estimate β h ≤ ε := by
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4
    (show |rate b| < 1 by rwa [abs_of_nonneg (range hb)])).const_mul (6 * 8^4)
  rw [mul_zero] at ht
  obtain ⟨H,hH⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
  refine ⟨H, fun h hh β hβ hβb => ?_⟩
  have hp : rate β ^ (2*h.val) ≤ rate b ^ h.val :=
    (pow_le_pow_left₀ (range hβ) (rate_mono hβb) _).trans
      (pow_le_pow_of_le_one (range hb) hr.le (by omega))
  calc
    estimate β h ≤ 6 * (8 * (h.val:ℝ))^4 * (rate b)^h.val :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 6 * 8^4 * ((h.val:ℝ)^4 * rate b ^ h.val) := by ring
    _ ≤ ε := (hH h.val hh).le

theorem example_rate : rate (1/100) < 1 := by
  unfold rate base
  linarith only [Real.add_one_le_exp (-4 * (1/100))]

theorem eventually_large {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
    (W : WilsonData B C) :
    ∀ᶠ N : ℕ in atTop, ∀ p, ∀ h : ℕ+, 1 ≤ estimate (C.beta N p) h := by
  have hr : 1 ≤ rate 1 := by
    unfold rate base
    rw [mul_one,Real.exp_neg]
    have he : (Real.exp 4)⁻¹ ≤ (5:ℝ)⁻¹ := by
      have h5 : 5 ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp 4]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h5
    linarith only [he]
  filter_upwards [Orbit.late_beta W 1] with N hn p h
  have hh : (1:ℝ) ≤ (h.val:ℝ) := by exact_mod_cast h.property
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) hh)))
    (one_le_pow₀ (hr.trans (rate_mono (hn p))))

end Bond
