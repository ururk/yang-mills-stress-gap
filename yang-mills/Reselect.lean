import PhaseMinimum
import PhaseTrace
import Wick
import November

/-! Reconstruct the same Wilson hierarchy in any of its vacuum sectors.
All lattice data, the volume subsequence and the phase measure are unchanged.
Only the selected character, its Wightman theory and its tube are replaced. -/
noncomputable section
namespace PhaseChoice
open YangMills Filter

section
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

def reselect (P : Reconstruction.Phases T) (i : T.Character) : Hierarchy C :=
  { T with
    H := (P.phaseTheory i).1
    theory := (P.phaseTheory i).2
    selected := i
    continuation := fun {n} v z x =>
      (P.source i).wave n z x (fun k => T.toLabel (v k).1 (v k).2) }

theorem recons (hr : T.Reconstructed) (P : Reconstruction.Phases T) (i : T.Character) :
    (reselect P i).Reconstructed := by
  let S := P.source i
  refine ⟨S.axioms, S.faithful, hr.injective, ?_, hr.covers, hr.represents, hr.normalized,
    hr.fullSupport, hr.permutation, hr.smooth, hr.characterContinuity, hr.mixture,
    fun {n} v x => S.holomorphic n (fun k => T.toLabel (v k).1 (v k).2) x,
    fun {n} => S.euclidean n, ?_⟩
  · obtain ⟨a,f,ha⟩ := hr.acts
    refine ⟨a, S.faithful (T.toLabel a.1 a.2) ?_⟩
    intro hz
    exact ha (by rw [hz, map_zero, LinearMap.zero_apply])
  · intro n v height hm tests
    let l := fun k => T.toLabel (v k).1 (v k).2
    obtain ⟨f,hf,he⟩ := S.tensor n l tests
    have h := S.boundary n l height hm f
    rw [he] at h
    simp_rw [hf] at h
    exact h

theorem traceTest (hr : T.Reconstructed) (ht : T.TraceTest) (P : Reconstruction.Phases T)
    (hb : FixedFields.PhaseBound T) (i : T.Character) : (reselect P i).TraceTest := by
  have hs := shortDistance hr ht P hb i
  exact ⟨ht.linearInsertion, ht.unitInsertion, (P.source i).unitOperator, centered P i,
    ht.amplitudePositive, hs, November.Wick.euclidean_excludes hs ht.amplitudePositive⟩

def transferWard (W : T.StressWardLaws) (P : Reconstruction.Phases T) (i : T.Character) :
    (reselect P i).StressWardLaws :=
  ⟨W.derivative, W.derivativeInsertion, W.act, W.identity, W.composition, W.continuous,
    W.covariance, W.generator, W.infinitesimal, W.symmetric, W.divergence, W.tensor,
    W.translation, W.rotation⟩

end

open YangMills.Wilson
open November (hierarchy source)
theorem continuum {g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (source g)} {C : WilsonFamily (source g)}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {o : ℕ → ℕ} {T : Hierarchy C} (ho : StrictMono o)
    (h : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T) (i : T.Character) :
    November.Continuum o (hierarchy (reselect P i)) := by
  obtain ⟨X,hX⟩ := h.ultraviolet
  obtain ⟨W⟩ := h.ward
  have hr := recons h.reconstruction P i
  have ht := traceTest h.reconstruction h.trace P hX.fixedFields.phaseBound i
  have hp : (hierarchy (reselect P i)).Properties o :=
    ⟨h.smeared, November.reconstruct hr, November.ope ⟨h.ope.coefficients, h.ope.remainder⟩,
      November.trace ht⟩
  exact ⟨November.regular lattice.regular, ho, hp,
    November.curvature (B := B) ⟨X.radius,X.positive,X.decreasing,X.tendsToZero,X.frame⟩,
    November.stress hr ht (transferWard W P i),
    (Spectral.finite_cutoff _).mpr (Spectral.excited_of_trace _ hp (November.trace_ne ht))⟩

def SomeEnvelope {g : GaugeGroup} (run : Construction g) : Prop :=
  ∃ (p : ℕ → ℕ) (hi : StrictMono p) (m K : ℝ), 0 < m ∧
    Envelope (run.refine p hi).hierarchy m K

theorem target_of_one_envelope
    (input : ∀ g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      g.IsSimple → ∃ (B : Maxwell.Reference (source g)) (run : Construction (source g)),
        run.Realizes B ∧ SomeEnvelope run) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  intro g hg
  obtain ⟨B,run,⟨_,lattice,values,_,hc⟩,p,hi,m,K,hm,hw⟩ := input g hg
  have h := hc p hi
  obtain ⟨P⟩ := h.vacuumSectors
  obtain ⟨i,hgap⟩ := one_gap h.reconstruction P hm hw
  have r := continuum (hi.comp (run.refine p hi).increasing) h P i
  exact ⟨_,r.regular,_,r.increasing,_,r.properties,r.curvature,r.stress,
    November.of_lower r ⟨_,StressGap.width_pos hm,hgap⟩⟩

theorem target_of_envelope (pub : November.Published)
    (hw : ∀ g : GaugeGroup, g.IsSimple → ∀ (B : Maxwell.Reference g) (run : Construction g),
      run.Realizes B → SomeEnvelope run) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_envelope
  intro g hg
  obtain ⟨B,run,hr⟩ := pub (source g) hg
  exact ⟨B,run,hr,hw (source g) hg B run hr⟩

end PhaseChoice
