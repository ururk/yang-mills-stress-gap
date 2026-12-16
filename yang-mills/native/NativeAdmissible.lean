import NativeInsert
import DualTarget

/-! AdmissibleLattice supplies all axis swaps. The selected hierarchy
and its projection do not need to be unfolded. -/
noncomputable section
namespace NativeStress
open YangMills YangMills.Wilson YangMills.PerturbativeMatching WilsonPair Filter

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {run : Construction g} {L : WilsonData B C}

theorem admissible_rotates (h : AdmissibleLattice L) : Count.Rotates C := by
  obtain ⟨A,e,ha,_⟩ := h
  rw [← e]
  exact closed A ha

theorem decay_of_admissible {D : WilsonData B run.family} (hr : run.Realizes B)
    (ha : AdmissibleLattice D) (hb : Count.TwoBoxes run.family) : Decays run :=
  Count.boxes_decay hr (admissible_rotates ha) hb

/-- Failure of the continuum stress estimate forces a lower bound on both
ordered tails of the original unrefined family. -/
theorem pressure_obstruction {D : WilsonData B run.family} (hr : run.Realizes B)
    (ha : AdmissibleLattice D) (h : ¬ Decays run)
    {δ c : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hc : 0 < c) :
    ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      let H := (run.family.period p).val/2
      let t := Count.length c H
      δ * Real.log H < Count.logBox run.family N p H t -
        (t:ℝ) / H * Count.logBox run.family N p H H := by
  by_contra hn
  apply h
  apply decay_of_admissible hr ha
  refine ⟨δ,c,hd,hd',hc,?_⟩
  simpa only [not_eventually,not_lt] using hn

theorem target_of_admissible
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (R : Maxwell.Reference (November.source G))
        (X : Construction (November.source G)) (D : WilsonData R X.family),
          X.Realizes R ∧ AdmissibleLattice D ∧ Count.TwoBoxes X.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply Count.target_of_rotation
  intro G hg
  obtain ⟨R,X,D,hx,ha,hb⟩ := input G hg
  exact ⟨R,X,hx,admissible_rotates ha,hb⟩

end NativeStress
