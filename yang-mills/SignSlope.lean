import CutCompact

/-! If the sign penalty exceeds the four-dimensional volume exponent,
the sum of single-face weights at a fixed physical period tends to zero. -/

namespace Signs
open YangMills YangMills.Wilson Filter
open scoped Topology

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

theorem running (W : WilsonData B C) (p : ℕ) :
    Tendsto (fun N => C.beta N p / Real.log (C.denominator N).val)
      atTop (𝓝 (2 * wilsonOneLoop B)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [W.running ε hε] with N hN
  simpa only [Real.dist_eq, WilsonFamily.mesh, inv_inv] using hN p

theorem suppression (W : WilsonData B C) {r : ℝ} (_hr : 0 < r)
    (hs : 4 < r * (2 * wilsonOneLoop B)) (p : ℕ) :
    Tendsto (fun N => ((C.denominator N).val : ℝ)^4 * Real.exp (-r * C.beta N p))
      atTop (𝓝 0) := by
  have hd : Tendsto (fun N => ((C.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have hl : Tendsto (fun N => Real.log (C.denominator N).val) atTop atTop :=
    Real.tendsto_log_atTop.comp hd
  have ht : Tendsto (fun N => 4 - r * (C.beta N p / Real.log (C.denominator N).val))
      atTop (𝓝 (4 - r * (2 * wilsonOneLoop B))) :=
    tendsto_const_nhds.sub ((running W p).const_mul r)
  apply (Real.tendsto_exp_atBot.comp (hl.atTop_mul_neg (sub_neg.mpr hs) ht)).congr'
  filter_upwards [hl.eventually (eventually_gt_atTop 0),
    hd.eventually (eventually_gt_atTop 0)] with N hn hdN
  have he : ((C.denominator N).val : ℝ)^4 =
      Real.exp (4 * Real.log (C.denominator N).val) := by
    simpa only [Real.exp_log hdN, Nat.cast_ofNat] using
      (Real.exp_nat_mul (Real.log (C.denominator N).val) 4).symm
  rw [Function.comp_apply, he, ← Real.exp_add]
  congr 1
  field_simp
  ring

end Signs
