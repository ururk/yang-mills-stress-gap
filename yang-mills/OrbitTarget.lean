import OrbitEquivalence

/-! The two low-action tests retain the original scale obstruction
and each is sufficient for the exact conditional Yang–Mills target. -/
noncomputable section
namespace Orbit
open YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

variable {G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (November.source G)}
    {run : Construction (November.source G)}

theorem too_short (hr : run.Realizes B) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      ¬LimitedAt run.family a N p ∧ ¬LowAt run.family a N p := by
  obtain ⟨a,ha,he⟩ := Physical.no_early_test hr
  obtain ⟨W,_⟩ := hr.2
  refine ⟨a,ha,?_⟩
  filter_upwards [he] with p hp
  filter_upwards [hp,running_fits W,low_to_full W a] with N hn hf hl
  refine ⟨?_,fun hx => hn (hl p hx)⟩
  rintro ⟨t,ht,hu,hs⟩
  exact hn ⟨t,ht,hu,recover _ _ (hf p) hs⟩

theorem target_of_sublevel
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧ Window run.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply Physical.target_of_window
  intro H hH
  obtain ⟨b,r,hr,hw⟩ := input H hH
  obtain ⟨W,_⟩ := hr.2
  obtain ⟨K,hK,he⟩ := (window_iff W).mp hw
  exact ⟨b,r,hr,K,hK,Physical.direct he⟩

theorem target_of_low
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧ LowWindow run.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_sublevel
  intro H hH
  obtain ⟨b,r,hr,hw⟩ := input H hH
  obtain ⟨W,_⟩ := hr.2
  exact ⟨b,r,hr,(low_iff W).mp hw⟩

end Orbit
