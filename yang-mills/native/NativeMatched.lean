import NativeAdmissible
import DualSlices
import YangMills.PerturbativeMatching

/-! The matching theorem is a parameter. Only its data types and the proof
of MatchedRun.realizes are imported from the matching interface. -/
noncomputable section
namespace NativeStress
open YangMills YangMills.Wilson YangMills.PerturbativeMatching WilsonPair Filter

variable {g : GaugeGroup} {run : Construction g}

/-- The type of YangMills.perturbativeMatching in Comparators/Matching/Solution. -/
def Matching : Prop :=
  ∀ G : GaugeGroup, G.IsSimple → ∃ X : Construction G, Nonempty (MatchedRun X)

theorem rotates (M : MatchedRun run) : Count.Rotates run.family :=
  admissible_rotates M.admissible

theorem decay_of_matched (M : MatchedRun run) (hb : Count.TwoBoxes run.family) :
    Decays run :=
  decay_of_admissible M.realizes M.admissible hb

/-- One successful run for each qualifying group suffices. -/
theorem target_of_matched
    (input : ∀ G : GaugeGroup, G.IsSimple → ∃ X : Construction G,
      Nonempty (MatchedRun X) ∧ Count.TwoBoxes X.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_admissible
  intro G hg
  obtain ⟨X,⟨M⟩,hb⟩ := input (November.source G) hg
  exact ⟨_,X,M.lattice,M.realizes,M.admissible,hb⟩

/-- One normalized two-section distribution per successful cutoff suffices. -/
theorem target_of_matched_info
    (input : ∀ G : GaugeGroup, G.IsSimple → ∃ X : Construction G,
      Nonempty (MatchedRun X) ∧ Count.LowInfo X.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_matched
  intro G hg
  obtain ⟨X,⟨M⟩,hi⟩ := input G hg
  have ev (p : ℕ) : Even (X.family.period p).val :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (M.trajectory.periodFour p))
  exact ⟨X,⟨M⟩,Count.boxes_of_info ev hi⟩

/-- Given the upstream matching statement, it suffices to verify the
two-box estimate on the selected family for each group. -/
theorem target (pub : Matching)
    (h : ∀ (G : GaugeGroup) (hg : G.IsSimple), Count.TwoBoxes (pub G hg).choose.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_matched
  intro G hg
  exact ⟨_,(pub G hg).choose_spec,h G hg⟩

/-- If the target is false despite matching, one group forces the lower
bound on every matched run, eventually on both ordered tails. -/
theorem obstruction (pub : Matching)
    (h : ¬ (type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main)) :
    ∃ G : GaugeGroup, G.IsSimple ∧ (∃ X : Construction G, Nonempty (MatchedRun X)) ∧
      ∀ X : Construction G, MatchedRun X → ∀ δ c : ℝ, 0 ≤ δ → δ < 1/2 → 0 < c →
        ∀ᶠ p in atTop, ∀ᶠ N in atTop,
          let H := (X.family.period p).val/2
          let t := Count.length c H
          δ * Real.log H < Count.logBox X.family N p H t -
            (t:ℝ) / H * Count.logBox X.family N p H H := by
  by_contra hn
  apply h
  apply target_of_matched
  intro G hg
  by_contra hx
  apply hn
  refine ⟨G,hg,pub G hg,?_⟩
  intro X M δ c hd hd' hc
  by_contra bad
  apply hx
  refine ⟨X,⟨M⟩,δ,c,hd,hd',hc,?_⟩
  simpa only [not_eventually, not_lt] using bad

end NativeStress
