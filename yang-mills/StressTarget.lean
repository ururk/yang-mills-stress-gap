import StressGap

/-! The analytic reduction for one Wilson realization and the original
Left to Solve statement. The target is used only through its type. -/
noncomputable section
namespace WilsonPair
open YangMills YangMills.Wilson

variable {g : GaugeGroup} {B : Maxwell.Reference g} {run : Construction g}

/-- One refinement per group is enough. Both the rate and the prefactor
may depend on that choice. The two limits precede the large-time estimate. -/
def Decays (run : Construction g) : Prop :=
  ∃ (p : ℕ → ℕ) (hi : StrictMono p) (m K : ℝ), 0 < m ∧ 0 ≤ K ∧
    Sparse (run.refine p hi).hierarchy m K

theorem Decays.lower (hd : Decays run) (hr : run.Realizes B) :
    ∃ (p : ℕ → ℕ) (hi : StrictMono p) (d : ℝ), 0 < d ∧
      (run.refine p hi).hierarchy.theory.energyMomentum.projection (Spectral.band d) = 0 := by
  obtain ⟨p, hi, m, K, hm, _, hw⟩ := hd
  obtain ⟨_, _, _, _, hc⟩ := hr
  obtain ⟨P⟩ := (hc p hi).vacuumSectors
  exact ⟨p, hi, _, StressGap.width_pos hm, selected_gap (hc p hi).reconstruction P hm hw⟩

/-- Equivalence to an estimate on finite Wilson integrals for a single
fixed energy-density token. The quantifier order permits separation-dependent
lower cutoffs on the volume and mesh indices. -/
theorem decays_iff_finite (hr : run.Realizes B) :
    Decays run ↔ ∃ (p : ℕ → ℕ) (hi : StrictMono p) (v : run.family.Token)
      (m K : ℝ), 0 < m ∧ 0 ≤ K ∧
      StressTest (p ∘ (run.refine p hi).indices) (run.refine p hi).hierarchy v ∧
      FiniteBound run.family (p ∘ (run.refine p hi).indices) v m K := by
  constructor
  · rintro ⟨p, hi, m, K, hm, hK, hw⟩
    obtain ⟨_, _, _, hf, hc⟩ := hr
    obtain ⟨v, ht⟩ := test hf (hi.comp (run.refine p hi).increasing) (hc p hi)
    exact ⟨p, hi, v, m, K * Real.exp (-m) + 1, hm, by positivity, ht,
      ht.finite_of_sparse hw⟩
  · rintro ⟨p, hi, v, m, K, hm, hK, ht, hw⟩
    exact ⟨p, hi, m, K * Real.exp m, hm, by positivity, ht.sparse_of_finite hw⟩

/-- Only one realization carrying the estimate per simple group is required. -/
theorem target_of_one_decay
    (input : ∀ g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      g.IsSimple → ∃ (B : Maxwell.Reference (November.source g))
        (run : Construction (November.source g)), run.Realizes B ∧ Decays run) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply November.of_one_run
  intro g hg
  obtain ⟨B, run, hr, hd⟩ := input g hg
  exact ⟨B, run, hr, hd.lower hr⟩

/-- A separate formulation with the public existence statement explicit.
Here a decay theorem that applies to any supplied realization suffices. -/
theorem target_of_decay (pub : November.Published)
    (hw : ∀ g : GaugeGroup, g.IsSimple → ∀ (B : Maxwell.Reference g) (run : Construction g),
      run.Realizes B → Decays run) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_decay
  intro g hg
  obtain ⟨B, run, hr⟩ := pub (November.source g) hg
  exact ⟨B, run, hr, hw (November.source g) hg B run hr⟩

end WilsonPair
