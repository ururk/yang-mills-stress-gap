import SignSlope

/-! A gentle cutoff sequence reaches every large lattice scale with an
arbitrarily small excess in the logarithmic coupling slope. -/
namespace Flow
open YangMills YangMills.Wilson Filter
open scoped Topology

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

private lemma log_growth (C : WilsonFamily g) :
    Tendsto (fun n => Real.log (C.denominator n).val) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)

/-- The running limit still holds when the bare parameter is read at the
next mesh and the logarithm at the current one. -/
theorem next_running (T : WilsonTrajectory B C) (W : WilsonData B C) (p : ℕ) :
    Tendsto (fun n => C.beta (n+1) p / Real.log (C.denominator n).val)
      atTop (𝓝 (2 * wilsonOneLoop B)) := by
  have h₁ := (Signs.running W p).comp (tendsto_add_atTop_nat 1)
  have h₂ := h₁.mul (T.gentle.const_add 1)
  rw [add_zero, mul_one] at h₂
  apply h₂.congr'
  filter_upwards [(log_growth C).eventually (eventually_gt_atTop 0),
    ((log_growth C).comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop 0)]
    with n hn hn'
  have he : (C.denominator (n+1)).val = (C.denominator n).val * wilsonBlock C n :=
    (Nat.mul_div_cancel' (T.divides n)).symm
  have hb : 0 < (wilsonBlock C n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (T.blockLarge n))
  have hd : 0 < ((C.denominator n).val : ℝ) := Nat.cast_pos.mpr (C.denominator n).property
  have he' : Real.log (C.denominator (n+1)).val =
      Real.log (C.denominator n).val + Real.log (wilsonBlock C n : ℝ) := by
    rw [he, Nat.cast_mul, Real.log_mul hd.ne' hb.ne']
  change 0 < Real.log (C.denominator (n+1)).val at hn'
  change C.beta (n+1) p / Real.log (C.denominator (n+1)).val *
    (1 + Real.log (wilsonBlock C n : ℝ) / Real.log (C.denominator n).val) = _
  field_simp
  rw [he']

theorem calendar (T : WilsonTrajectory B C) (W : WilsonData B C) (p : ℕ) {a c : ℝ}
    (ha : 0 < a) (hc : 2 * wilsonOneLoop B < c) (M : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ N : ℕ, M ≤ N ∧ (t : ℝ) ≤ a * (C.denominator N).val ∧
      0 < C.beta N p ∧ C.beta N p < c * Real.log t := by
  have hd : Tendsto (fun n => a * ((C.denominator n).val : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop).const_mul_atTop ha
  have ht := next_running T W p
  have hs : 0 < 2 * wilsonOneLoop B := mul_pos (by norm_num) W.positive
  have hu : Tendsto (fun n => c * (1 + Real.log a / Real.log (C.denominator n).val))
      atTop (𝓝 c) := by
    simpa using (((tendsto_const_nhds (x := Real.log a)).div_atTop (log_growth C)).const_add
      (1 : ℝ)).const_mul c
  have step : ∀ᶠ n in atTop, M ≤ n ∧ 0 < C.beta (n+1) p ∧
      C.beta (n+1) p < c * Real.log (a * (C.denominator n).val) := by
    filter_upwards [eventually_ge_atTop M, ht.eventually (lt_mem_nhds hs),
      ht.eventually_lt hu hc, (log_growth C).eventually (eventually_gt_atTop 0)]
      with n hn hpos hlt hlog
    have hd' : 0 < ((C.denominator n).val : ℝ) := Nat.cast_pos.mpr (C.denominator n).property
    refine ⟨hn, (div_pos_iff_of_pos_right hlog).mp hpos, ?_⟩
    rw [Real.log_mul ha.ne' hd'.ne']
    apply ((div_lt_iff₀ hlog).mp hlt).trans_eq
    field_simp
    ring
  obtain ⟨k,hk⟩ := eventually_atTop.mp step
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (a * (C.denominator k).val))] with t ht'
  have he : ∃ n : ℕ, (t : ℝ) ≤ a * (C.denominator n).val :=
    (hd.eventually (eventually_ge_atTop (t : ℝ))).exists
  have hmin := Nat.find_spec he
  have hbig : k < Nat.find he := by
    by_contra! h
    exact ht'.not_ge (hmin.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (C.denominatorStrict.monotone h)) ha.le))
  let n := Nat.find he - 1
  have hn : Nat.find he = n+1 := by unfold n; omega
  have hlow : a * (C.denominator n).val < (t : ℝ) :=
    lt_of_not_ge (Nat.find_min he (show n < Nat.find he by omega))
  obtain ⟨hM,hp,hb⟩ := hk n (by omega)
  rw [hn] at hmin
  have hd' : 0 < ((C.denominator n).val : ℝ) := Nat.cast_pos.mpr (C.denominator n).property
  exact ⟨n+1, by omega, hmin, hp, hb.trans_le (mul_le_mul_of_nonneg_left
    (Real.log_le_log (mul_pos ha hd') hlow.le) (hs.trans hc).le)⟩

end Flow
