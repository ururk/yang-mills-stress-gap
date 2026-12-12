import Mathlib
import YangMills.Existence

/-! Topology of the finite configuration space and normalization of
continuous observables against the exact Wilson density. -/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson MeasureTheory Set TopologicalSpace

open scoped Matrix.Norms.L2Operator in
theorem compact_unitary (n : ℕ) : CompactSpace (UnitaryRepresentation n) := by
  let A := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
  have h : IsCompact (unitary A : Set A) := by
    refine (isCompact_closedBall (0 : A) 1).of_isClosed_subset isClosed_unitary ?_
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (CStarRing.norm_of_mem_unitary hx).le
  exact isCompact_iff_compactSpace.mp h

scoped instance imageCompact (g : GaugeGroup) : CompactSpace g.image := by
  let := compact_unitary g.n
  exact isCompact_iff_compactSpace.mp g.imageClosed.isCompact

scoped instance imageCountable (g : GaugeGroup) : SecondCountableTopology g.image := by
  let A := Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ
  have h : SecondCountableTopology A := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have hu : SecondCountableTopology (UnitaryRepresentation g.n) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

variable {g : GaugeGroup} {l : ℕ+}

theorem continuous_energy (g : GaugeGroup) (l : ℕ+) :
    Continuous (wilsonEnergy (g:=g) (l:=l)) := by
  unfold wilsonEnergy
  refine continuous_finsetSum _ fun p _ => ?_
  have hp : Continuous (fun U : Configuration g l =>
      plaquette U p.1 p.2.val.1 p.2.val.2) := by
    unfold plaquette
    fun_prop
  have hm := hp.subtype_val.subtype_val
  exact continuous_const.sub ((Complex.continuous_re.comp hm.matrix_trace).div_const _)

theorem partition_pos (g : GaugeGroup) (l : ℕ+) (β : ℝ) (μ : Measure g.image)
    [IsProbabilityMeasure μ] :
    0 < ∫ U : Configuration g l, Real.exp (-β * wilsonEnergy U) ∂(Measure.pi fun _ => μ) := by
  have hc : Continuous (fun U => Real.exp (-β * wilsonEnergy (g:=g) (l:=l) U)) :=
    (continuous_const.mul (continuous_energy g l)).rexp
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp [Function.support, (Real.exp_pos _).ne']

theorem wilson_integral (g : GaugeGroup) (l : ℕ+) (β : ℝ) (μ : Measure g.image)
    (F : Configuration g l → ℂ) :
    (∫ U, F U ∂wilsonLaw g l β μ) =
      (∫ U, (Real.exp (-β * wilsonEnergy U) : ℂ) * F U ∂(Measure.pi fun _ => μ)) /
        ((∫ U : Configuration g l, Real.exp (-β * wilsonEnergy U)
          ∂(Measure.pi fun _ => μ) : ℝ) : ℂ) := by
  let ν : Measure (Configuration g l) := Measure.pi fun _ => μ
  let w := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  let Z := ∫ U, w U ∂ν
  have hw : Continuous w := (continuous_const.mul (continuous_energy g l)).rexp
  have hz : 0 ≤ Z := integral_nonneg fun U => (Real.exp_pos _).le
  change (∫ U, F U ∂ν.withDensity (fun U => ENNReal.ofReal (w U / Z))) =
    (∫ U, (w U : ℂ) * F U ∂ν) / (Z:ℂ)
  rw [integral_withDensity_eq_integral_toReal_smul (hw.div_const Z).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  filter_upwards with U
  rw [ENNReal.toReal_ofReal (div_nonneg (show 0 ≤ w U from (Real.exp_pos _).le) hz),
    Complex.real_smul,Complex.ofReal_div,div_mul_eq_mul_div]

end WilsonCut
