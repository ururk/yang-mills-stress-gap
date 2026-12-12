import November

/-! Pull back the lattice observables through a continuous group
homomorphism while preserving the fields of the continuum hierarchy. -/

noncomputable section
namespace Signs
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter

variable {g h : GaugeGroup}

def pull (π : g.image →* h.image) (μ : Measure g.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (c : ℝ) (C : WilsonFamily h) :
    WilsonFamily g :=
  ⟨C.period, C.denominator, C.periodStrict, C.denominatorStrict,
    fun N p => C.beta N p / c, μ, inferInstance, inferInstance, C.Token,
    fun N p v x U => C.insertion N p v x (fun e => π (U e))⟩

theorem regular (π : g.image →* h.image) (μ : Measure g.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] {c : ℝ} (hc : 0 < c)
    (hπ : Continuous π) {C : WilsonFamily h} (W : WilsonRegularity C) :
    WilsonRegularity (pull π μ c C) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨s, hs, ht⟩ := W.running
    refine ⟨s / c, div_pos hs hc, fun ε hε => ?_⟩
    filter_upwards [ht (ε*c) (mul_pos hε hc)] with N hN
    intro p
    change |C.beta N p / c / Real.log (C.mesh N)⁻¹ - s / c| < ε
    rw [div_right_comm, ← sub_div, abs_div, abs_of_pos hc, div_lt_iff₀ hc]
    exact hN p
  · intro N p v x
    exact (W.continuous N p v x).comp
      (continuous_pi fun e => hπ.comp (continuous_apply e))
  · intro N p v x t U
    simp only [pull, map_mul, map_inv]
    exact W.invariant N p v x (fun y => π (t y)) (fun e => π (U e))
  · intro v
    obtain ⟨stencil, hst⟩ := W.localSupport v
    refine ⟨stencil, ?_⟩
    intro N p x sites U V he
    exact hst N p x (fun e => π (U e)) (fun e => π (V e))
      (fun e h₁ h₂ => congrArg π (he e h₁ h₂))

def lift (π : g.image →* h.image) (μ : Measure g.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (c : ℝ) {C : WilsonFamily h}
    (T : Hierarchy C) : Hierarchy (pull π μ c C) :=
  @Hierarchy.mk g (pull π μ c C) T.H T.labels T.theory T.Field T.fieldAdd T.fieldSpace
    T.fieldFinite T.toLabel T.project T.Character T.characterMetric T.characterSets
    T.characterBorel T.characterCompact T.phaseMeasure T.selected T.correlation
    T.continuation T.Channel T.finiteChannels T.actor T.coefficient T.centeredTrace

end Signs
