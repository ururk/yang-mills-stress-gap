import TrainFinite
import Reselect

/-! A test on finite Wilson integrals for a gap in at least one phase.
It does not require a common gap in the mixture. -/
noncomputable section
namespace PhaseChoice
open YangMills YangMills.Wilson Filter WilsonPair

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

/-- At arbitrarily large separations there is a finite odd degree with
a large enough shifted moment. All coefficients use one fixed token. -/
def TrainBound (C : WilsonFamily g) (o : ℕ → ℕ) (v : C.Token) (m K : ℝ) : Prop :=
  ∃ᶠ j : ℕ in atTop, Below C o v j (K * Real.exp (-m * (j:ℝ)))

theorem train_envelope (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {m K : ℝ} (ht : TrainBound C o v m K) : Envelope T m K := by
  apply ht.mono
  intro j hj
  obtain ⟨i,hi⟩ := (below_iff hf ho hc hv j _).mp hj
  exact ⟨i,.inl hi.le⟩

/-- The forward direction gives an explicit width. The reverse direction
can use the actual lower gap as the exponential rate. -/
theorem train_iff_gap (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    {v : C.Token} (hv : T.project v = density T) :
    (∃ m K, 0 < m ∧ TrainBound C o v m K) ↔ (∃ i d, 0 < d ∧ Gap P i d) := by
  constructor
  · rintro ⟨m,K,hm,ht⟩
    obtain ⟨i,h⟩ := one_gap hc.reconstruction P hm (train_envelope hf ho hc hv ht)
    exact ⟨i,_,StressGap.width_pos hm,h⟩
  rintro ⟨i,d,hd,h⟩
  obtain ⟨_,hp⟩ := density_pairs P i
  refine ⟨d,D T (density T) i 0 + 1,hd,Eventually.frequently (Eventually.of_forall fun j =>
    (below_iff hf ho hc hv j _).mpr ⟨i,?_⟩)⟩
  refine lt_of_le_of_lt (hp.laplace.bound_of_gap (d := d) (fun k => ?_) j)
    (mul_lt_mul_of_pos_right (lt_add_one _) (Real.exp_pos _))
  apply (Spectral.proj_iff (November.energy (P.phaseTheory i).2.energyMomentum) _
    (Spectral.band_meas d)).mp
  change (P.phaseTheory i).2.energyMomentum.projection _ _ = 0
  unfold Gap at h
  rw [h]
  rfl

def Tested (run : Construction g) : Prop :=
  ∃ (p : ℕ → ℕ) (hi : StrictMono p) (v : run.family.Token) (m K : ℝ),
    0 < m ∧ (run.refine p hi).hierarchy.project v = density (run.refine p hi).hierarchy ∧
    TrainBound run.family (p ∘ (run.refine p hi).indices) v m K

theorem tested_iff_envelope {run : Construction g} (hr : run.Realizes B) :
    Tested run ↔ SomeEnvelope run := by
  obtain ⟨_,lattice,values,hf,hc⟩ := hr
  constructor
  · rintro ⟨p,hi,v,m,K,hm,hv,ht⟩
    exact ⟨p,hi,m,K,hm,train_envelope hf (hi.comp (run.refine p hi).increasing)
      (hc p hi) hv ht⟩
  rintro ⟨p,hi,m,K,hm,hw⟩
  have h := hc p hi
  obtain ⟨P⟩ := h.vacuumSectors
  obtain ⟨v,hv⟩ := h.reconstruction.represents (density _)
  obtain ⟨i,hg⟩ := one_gap h.reconstruction P hm hw
  obtain ⟨d,M,hd,ht⟩ := (train_iff_gap hf (hi.comp (run.refine p hi).increasing)
    h P hv).mpr ⟨i,_,StressGap.width_pos hm,hg⟩
  exact ⟨p,hi,v,d,M,hd,hv,ht⟩

theorem target_of_one_test
    (input : ∀ g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      g.IsSimple → ∃ (B : Maxwell.Reference (November.source g))
        (run : Construction (November.source g)), run.Realizes B ∧ Tested run) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_envelope
  intro g hg
  obtain ⟨B,run,hr,ht⟩ := input g hg
  exact ⟨B,run,hr,(tested_iff_envelope hr).mp ht⟩

theorem target_of_test (pub : November.Published)
    (hw : ∀ g : GaugeGroup, g.IsSimple → ∀ (B : Maxwell.Reference g) (run : Construction g),
      run.Realizes B → Tested run) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_test
  intro g hg
  obtain ⟨B,run,hr⟩ := pub (November.source g) hg
  exact ⟨B,run,hr,hw (November.source g) hg B run hr⟩

end PhaseChoice
