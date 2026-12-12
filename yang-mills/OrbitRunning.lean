import OrbitBall
import OrbitMean
import SignSlope

/-! Weak-coupling control of the action per site, uniform over all
rectangular volumes. The running estimate is uniform in the period. -/
noncomputable section
namespace Orbit
open MeasureTheory Filter YangMills YangMills.Wilson
open scoped WilsonCut

variable {g : GaugeGroup}

theorem small_density (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ l : Rect.Size, density μ l β < ε :=
  small_mean μ (patch μ) ε he

variable {B : Maxwell.Reference g} {C : WilsonFamily g}

theorem late_beta (W : WilsonData B C) (x : ℝ) :
    ∀ᶠ N in atTop, ∀ p, x ≤ C.beta N p := by
  have hd : Tendsto (fun N => ((C.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have hl : Tendsto (fun N => Real.log (C.denominator N).val) atTop atTop :=
    Real.tendsto_log_atTop.comp hd
  have hw := W.positive
  filter_upwards [W.running _ hw, hl.eventually (eventually_gt_atTop 0),
    (hl.const_mul_atTop hw).eventually (eventually_ge_atTop x)] with N hn hp hx p
  have he : |C.beta N p / Real.log (C.denominator N).val - 2 * wilsonOneLoop B| <
      wilsonOneLoop B := by
    simpa only [WilsonFamily.mesh,inv_inv] using hn p
  have ht : wilsonOneLoop B < C.beta N p / Real.log (C.denominator N).val := by
    linarith only [(abs_lt.mp he).1]
  exact hx.trans ((lt_div_iff₀ hp).mp ht).le

theorem late_density (W : WilsonData B C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p, ∀ l : Rect.Size, density C.haar l (C.beta N p) < ε := by
  let _ := C.probability
  let _ := C.invariantHaar
  obtain ⟨x,hx⟩ := eventually_atTop.1 (small_density C.haar he)
  filter_upwards [late_beta W x] with N hn p
  exact hx _ (hn p)

end Orbit
