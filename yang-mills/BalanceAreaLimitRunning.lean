import OrbitRunning

/-! A logarithmic area coefficient divided by a physical side length
in lattice units tends to zero uniformly in the prescribed period. -/
namespace Balance
open YangMills YangMills.Wilson Filter
open scoped Topology

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

theorem area_running (W : WilsonData B C) (A D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p, 4*(A + D*Real.log (C.beta N p)) / (C.denominator N).val < ε := by
  let d := fun N => ((C.denominator N).val:ℝ)
  have hd : Tendsto d atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have ha : Tendsto (fun N => A / d N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have hl : Tendsto (fun N => Real.log (d N) / d N) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hd
  let b := 3 * wilsonOneLoop B
  have ht : Tendsto (fun N => 4 * (A / d N + (|D| * b) * (Real.log (d N) / d N)))
      atTop (𝓝 0) := by
    simpa using (ha.add (hl.const_mul (|D| * b))).const_mul 4
  filter_upwards [W.running _ W.positive, Orbit.late_beta W 1,
    (Real.tendsto_log_atTop.comp hd).eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds he)] with N hn hb hp hu p
  have hw : |C.beta N p / Real.log (d N) - 2 * wilsonOneLoop B| < wilsonOneLoop B := by
    simpa only [d, WilsonFamily.mesh, inv_inv] using hn p
  change 0 < Real.log (d N) at hp
  have hβ : C.beta N p ≤ b * Real.log (d N) := by
    apply (div_le_iff₀ hp).mp
    unfold b
    linarith only [(abs_lt.mp hw).2]
  have hm : D * Real.log (C.beta N p) ≤ |D| * (b * Real.log (d N)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.log_nonneg (hb p))).trans
      (mul_le_mul_of_nonneg_left ((Real.log_le_self (zero_le_one.trans (hb p))).trans hβ)
        (abs_nonneg D))
  calc
    _ ≤ 4*(A + |D| * (b * Real.log (d N))) / d N :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_right hm _) (by norm_num)) (Nat.cast_nonneg _)
    _ = 4 * (A / d N + (|D| * b) * (Real.log (d N) / d N)) := by ring
    _ < ε := hu

end Balance
