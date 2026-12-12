import MirrorWidth

/-! On a realized trajectory, every sufficiently short physical scale
has a wide exceptional set. At a larger bounded physical scale an
integrated matched estimate would give the requested theorem. -/
noncomputable section
namespace Mirror
open YangMills YangMills.Wilson MeasureTheory Filter Physical
open Seam (box mass)

variable {G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (November.source G)} {run : Construction (November.source G)}

theorem short_scale (hr : run.Realizes B) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      ∀ h : ℕ, ∀ [NeZero h], 2 ≤ h → ((2*h:ℕ):ℝ) ≤ a * (run.family.denominator N).val →
      ∃ i, 1/350 < width run.family.haar (run.family.beta N p) (box h i) h (1/350) *
        |run.family.beta N p * mass (box h i) h| := by
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  obtain ⟨a,ha,he⟩ := no_early_test hr
  refine ⟨a,ha,?_⟩
  filter_upwards [he] with p hp
  filter_upwards [hp] with N hn h hh ht hl
  exact wide _ _ ht (lt_of_not_ge fun hs => hn ⟨2*h,by omega,hl,hs⟩)

theorem target_of_matched
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧
        ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
          ∃ h : ℕ+, 2 ≤ h.val ∧ ((2*h.val:ℕ):ℝ) ≤ K * (run.family.denominator N).val ∧
            Small run.family.haar (run.family.beta N p) h.val) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_window
  intro G hG
  obtain ⟨B,run,hr,K,hK,h⟩ := input G hG
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  refine ⟨B,run,hr,K,hK,direct (h.mono fun p hp => hp.mono ?_)⟩
  rintro N ⟨m,ht,hm,hb⟩
  exact ⟨2*m.val,Nat.le_mul_of_pos_right _ m.property,hm,test _ _ ht hb⟩

end Mirror
