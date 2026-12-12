import SignSplit
import SignWeight
import November

/-! Projecting each link to the matrix-group factor preserves all
continuous Wilson expectations at the rescaled coupling. -/
noncomputable section
namespace Signs
open MeasureTheory
open scoped WilsonCut Matrix.Norms.Frobenius

section
open YangMills (Axis GaugeGroup Configuration wilsonLaw)

variable {g h : GaugeGroup} {c r : ℝ}

private theorem numerator (S : Split g h c r) (π : g.image →* h.image) (hπ : Continuous π)
    (hp : ∀ u a, π (S.φ (u,a)) = u) (μ : Measure g.image) (ν : Measure h.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (l : Rect.Size) (β : ℝ) (f : Rect.Configuration h l → ℂ) (hf : Continuous f) :
    (∫ U : Rect.Configuration g l, (Real.exp (-β * Rect.wilsonEnergy U) : ℂ) *
      f (fun e => π (U e)) ∂(Rect.prior g l μ)) =
    (∫ U : Rect.Configuration h l, (Real.exp (-(c*β) * Rect.wilsonEnergy U) : ℂ) *
      f U ∂(Rect.prior h l ν)) * (partition l (Real.exp (-r*β)) : ℂ) := by
  have hm := S.merge_mp μ ν l
  have hc : Continuous (fun U : Rect.Configuration g l =>
      (Real.exp (-β * Rect.wilsonEnergy U) : ℂ) * f (fun e => π (U e))) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul (Rect.continuous_energy g l)).rexp).mul
      (hf.comp (continuous_pi fun e => hπ.comp (continuous_apply e)))
  have hi := integral_map (μ := (Rect.prior h l ν).prod
    (Measure.pi fun _ : Rect.Site l × Axis => coin)) hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at hi
  refine hi.trans ?_
  unfold partition
  rw [← coin_integral l (fun a => weight (Real.exp (-r*β)) (flux l a)),
    ← integral_complex_ofReal, ← integral_prod_mul (μ := Rect.prior h l ν)
    (ν := Measure.pi fun _ : Rect.Site l × Axis => coin)
    (fun U => (Real.exp (-(c*β) * Rect.wilsonEnergy U) : ℂ) * f U)
    (fun a => (weight (Real.exp (-r*β)) (flux l a) : ℂ))]
  apply integral_congr_ae
  filter_upwards with z
  obtain ⟨U, a⟩ := z
  have he : (fun e => π (S.merge (U,a) e)) = U := funext fun e => hp _ _
  rw [he, S.boltzmann, Complex.ofReal_mul]
  ring

private theorem expectation (S : Split g h c r) (π : g.image →* h.image) (hπ : Continuous π)
    (hp : ∀ u a, π (S.φ (u,a)) = u) (μ : Measure g.image) (ν : Measure h.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (l : ℕ+) (β : ℝ) (f : Configuration h l → ℂ) (hf : Continuous f) :
    (∫ U, f (fun e => π (U e)) ∂wilsonLaw g l β μ) =
      ∫ U, f U ∂wilsonLaw h l (c*β) ν := by
  rw [WilsonCut.wilson_integral, WilsonCut.wilson_integral]
  let L : Rect.Size := fun _ => l
  change (∫ U : Rect.Configuration g L, (Real.exp (-β * Rect.wilsonEnergy U) : ℂ) *
      f (fun e => π (U e)) ∂(Rect.prior g L μ)) / (Rect.normalizer μ L β : ℂ) =
    (∫ U : Rect.Configuration h L, (Real.exp (-(c*β) * Rect.wilsonEnergy U) : ℂ) *
      f U ∂(Rect.prior h L ν)) / (Rect.normalizer ν L (c*β) : ℂ)
  rw [numerator S π hπ hp μ ν L β f hf, factor S μ ν L β, Complex.ofReal_mul]
  exact mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr (partition_pos L (Real.exp_pos _)).ne')

end

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

/-- The normalized Wilson moment is independent of the binary gauge factor. -/
theorem moment {g h : GaugeGroup} {c r : ℝ}
    (S : Split (November.source g) (November.source h) c r)
    (π : g.image →* h.image) (hπ : Continuous π) (hp : ∀ u a, π (S.φ (u,a)) = u)
    (μ : Measure g.image) (ν : Measure h.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (l : ℕ+) (β : ℝ) (f : Configuration h l → ℂ) (hf : Continuous f) :
    (∫ U, f (fun e => π (U e)) ∂wilsonLaw g l β μ) =
      ∫ U, f U ∂wilsonLaw h l (c*β) ν :=
  expectation S π hπ hp μ ν l β f hf

end Signs
