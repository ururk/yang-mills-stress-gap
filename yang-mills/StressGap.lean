import ThresholdGap
import JointBoundary
import Smear
import Sparse

/-! # From sparse decay of one stress correlation to a mass gap

The main analytic theorem is `WilsonPair.phase_gap`. Its only inputs are
the reconstruction data on one hierarchy and the positive-rate bound (W).
The factor 6 cosh 10 is independent of the hierarchy and of the phase.
-/
noncomputable section
namespace WilsonPair
open YangMills MeasureTheory Filter
open scoped Topology
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {m K : ℝ}

theorem density_pairs (P : Reconstruction.Phases T) : EnergyPairs P b :=
  energyPairs_of_density P b rho rho_prob rho_shrink rho_def b_nonneg b_real

theorem density_moments (P : Reconstruction.Phases T) : Moments T (density T) :=
  (density_pairs P).moments

/-- Every character obeys the same one-step decay bound. The estimate is
on the unselected physical samples and need only hold at unbounded times. -/
theorem density_ratios (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (hw : Sparse T m K) :
    ∀ i j, D T (density T) i (j+1) ≤ Real.exp (-m) * D T (density T) i j := by
  let _ := hr.normalized
  let _ := hr.fullSupport
  have hs := (density_moments P).shape
  apply PhaseDecay.phase_decay T.phaseMeasure _ (contD hr (density T))
    hs.nonneg hs.decreasing hs.logconvex (C := K * Real.exp (-m))
  apply hw.mono
  intro j hj
  rw [mixtureD hr]
  rw [mul_add, mul_one, Real.exp_add, mul_comm (Real.exp (-m * (j:ℝ))), ← mul_assoc] at hj
  exact hj

/-- The smeared vector, compact support and localized charge integration
property are produced here. None is supplied as an extra hypothesis. -/
theorem phase_threshold (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (hw : Sparse T m K) (i : T.Character) :
    ∃ f : YangMills.TestFunction, HasCompactSupport ⇑f ∧ StressGap.AdmitsSpatialAverage f ∧
      (P.phaseTheory i).2.energyMomentum.projection (Spectral.band m)
        (phaseEnergy T (P.phaseTheory i) f) = 0 := by
  obtain ⟨f, σ, hf, ha, hσ, hs⟩ := phase_smear P i
  obtain ⟨ρ, hp⟩ := density_pairs P i
  have hd := dominated_of_averages (A := (P.phaseTheory i).2) (P.source i).axioms.w0
    _ hp.laplace σ hs
  refine ⟨f, hf, ha, ?_⟩
  apply (Spectral.proj_iff (November.energy (P.phaseTheory i).2.energyMomentum)
    (phaseEnergy T (P.phaseTheory i) f) (Spectral.band_meas m)).mpr
  exact band_null_of_ratios i (density_ratios hr P hw i) _ hd

/-- The lower gap on the full Hilbert space of every reconstructed phase. -/
theorem phase_gap (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (hm : 0 < m) (hw : Sparse T m K) (i : T.Character) :
    (P.phaseTheory i).2.energyMomentum.projection (Spectral.band (StressGap.width m)) = 0 := by
  obtain ⟨f, hf, ha, hv⟩ := phase_threshold hr P hw i
  exact StressGap.gap_of_threshold hr (P.source i).axioms (P.source i).translations
    (P.continuedStress i) hf ha hm hv

theorem selected_gap (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (hm : 0 < m) (hw : Sparse T m K) :
    T.theory.energyMomentum.projection (Spectral.band (StressGap.width m)) = 0 := by
  have h := phase_gap hr P hm hw T.selected
  rw [P.selectedTheory] at h
  exact h

theorem StressTest.gap_of_finite {o : ℕ → ℕ} {v : C.Token} (ht : StressTest o T v)
    (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (hm : 0 < m) (hw : FiniteBound C o v m K) :
    T.theory.energyMomentum.projection (Spectral.band (StressGap.width m)) = 0 :=
  selected_gap hr P hm (ht.sparse_of_finite hw)

end WilsonPair
