import SliceLocal

/-! The local covariance test feeds the physical size window. -/
noncomputable section
namespace Slice
open scoped WilsonCut
open YangMills YangMills.Wilson MeasureTheory Filter Physical

variable {G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (November.source G)} {run : Construction (November.source G)}

theorem short_links (hr : run.Realizes B) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      ∀ d : ℕ+, ((2*d.val:ℕ):ℝ) ≤ a * (run.family.denominator N).val →
      ∃ i : Fin 4, ∀ e f : Listing d i,
        ¬ Weak run.family.haar (run.family.beta N p) d i (path e) (path f)
          (fun _ _ => 1/(250*((boundary d i).card:ℝ))) := by
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  obtain ⟨a,ha,he⟩ := no_early_test hr
  refine ⟨a,ha,?_⟩
  filter_upwards [he] with p hp
  filter_upwards [hp] with N hn d hd
  exact strong_pair _ _ d (lt_of_not_ge fun hs =>
    hn ⟨2*d.val,Nat.le_mul_of_pos_right _ d.property,hd,hs⟩)

theorem target_of_local
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧
        ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
          ∃ d : ℕ+, ((2*d.val:ℕ):ℝ) ≤ K * (run.family.denominator N).val ∧
            LocalTest run.family.haar (run.family.beta N p) d) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_window
  intro G hG
  obtain ⟨B,run,hr,K,hK,h⟩ := input G hG
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  refine ⟨B,run,hr,K,hK,direct (h.mono fun p hp => hp.mono ?_)⟩
  rintro N ⟨m,hm,hb⟩
  exact ⟨2*m.val,Nat.le_mul_of_pos_right _ m.property,hm,local_test _ _ _ hb⟩

end Slice
