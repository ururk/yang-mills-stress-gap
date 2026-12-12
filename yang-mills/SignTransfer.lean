import SignMoment
import SignHierarchy

/-! Exact solution transfer through an independent binary factor.
The finite-dimensional integration comes before any limit. -/
noncomputable section
namespace Signs
open MeasureTheory TopologicalSpace
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

variable {g h : GaugeGroup} {c r : ℝ}

/-- No growth condition on the sign coupling is needed for normalized
expectations of observables pulled back through the projection. -/
theorem transfer (S : Split (November.source g) (November.source h) c r)
    (hc : 0 < c) (π : g.image →* h.image) (hπ : Continuous π)
    (hp : ∀ u a, π (S.φ (u,a)) = u) (A : Frame π) (sol : Solves h) : Solves g := by
  let : CompactSpace g.image := WilsonCut.imageCompact (November.source g)
  let μ : Measure g.image := Measure.haarMeasure ⊤
  let : IsProbabilityMeasure μ := by
    constructor
    simpa [μ] using (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts g.image)))
  let : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  obtain ⟨C,W,o,ho,T,hT,hB,hS,hG⟩ := sol
  let _ := C.probability
  let _ := C.invariantHaar
  have onto : Function.Surjective π := fun u => ⟨_,hp u 0⟩
  refine transport π μ A onto (regular π μ hc hπ W) ?_ ho T hT hB hS hG
  intro N p n v x
  let f := fun U => ∏ i, C.insertion N p (v i) (x i) U
  have hf : Continuous f :=
    continuous_finsetProd _ fun i _ => W.continuous N p (v i) (x i)
  have H := moment S π hπ hp μ C.haar (C.period p * C.denominator N) (C.beta N p / c) f hf
  rw [mul_div_cancel₀ _ hc.ne'] at H
  exact H

end Signs
