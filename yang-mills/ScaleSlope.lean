import Mathlib

/-! A bound valid at a strictly larger logarithmic slope reaches
arbitrarily small physical scales along the given cutoff sequence. -/

namespace Physical
open Filter
open scoped Topology

theorem below_slope (D : ℕ → ℕ+) (hD : StrictMono fun n => (D n).val)
    {b : ℕ → ℝ} {c c' : ℝ} (hc : 0 < c) (hcc : c < c')
    (hb : Tendsto (fun n => b n / Real.log (D n).val) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ t : ℕ, 2 ≤ t ∧ (t : ℝ) < ε * (D n).val ∧ b n ≤ c' * Real.log t := by
  have hd : Tendsto (fun n => ((D n).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD.tendsto_atTop
  have hl : Tendsto (fun n => Real.log (D n).val) atTop atTop :=
    Real.tendsto_log_atTop.comp hd
  let a := (c + c') / 2
  have ha : c < a := by unfold a; linarith
  have ha' : 0 < c' - a := by unfold a; linarith
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [hb.eventually (gt_mem_nhds ha), hl.eventually (eventually_gt_atTop 0),
    (hd.const_mul_atTop hhalf).eventually (eventually_ge_atTop 2),
    (hl.const_mul_atTop ha').eventually (eventually_ge_atTop (-(c' * Real.log (ε / 2))))]
    with n hn hnlog hsize hshift
  let x := ε / 2 * ((D n).val : ℝ)
  have hx : 2 ≤ x := hsize
  have hx' : 0 < x := by linarith
  refine ⟨⌈x⌉₊, ?_, ?_, ?_⟩
  · exact_mod_cast hx.trans (Nat.le_ceil x)
  · have ht := Nat.ceil_lt_add_one hx'.le
    have heq : ε * (D n).val = 2 * x := by unfold x; ring
    linarith
  · have hlog := Real.log_le_log hx' (Nat.le_ceil x)
    have heq : Real.log x = Real.log (ε / 2) + Real.log (D n).val :=
      Real.log_mul hhalf.ne' (by positivity)
    have hu := (div_lt_iff₀ hnlog).mp hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (hc.trans hcc).le)
    rw [heq]
    linarith

end Physical
