import SeamFaces

/-! Either a positive connected plaquette correlation is seen across
opposite strips, or the cube passes the pressure test. -/
noncomputable section
namespace Seam
open YangMills YangMills.Wilson MeasureTheory Filter Physical

variable {g : GaugeGroup} {μ : Measure g.image} {β : ℝ}

/-- A witness consists of one rectangle, two weakening parameters and
one plaquette in each of the two opposed strips. -/
def Witness (μ : Measure g.image) (β : ℝ) (h : ℕ) [NeZero h] : Prop :=
  ∃ i : Fin 4, ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ t ∈ Set.Ioo (0:ℝ) 1,
    ∃ p q : Face (box h i), 0 < share 1 (firstCut h) p ∧
      0 < share 1 (secondCut h) q ∧
      1/30000 < (β * mass (box h i) h)^2 * pair μ β h s t p q

theorem witness [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {h : ℕ} [NeZero h] (hx : 1/1000 < Physical.drop μ β (2*h)) : Witness μ β h := by
  by_contra hf
  apply hx.not_ge
  apply small_test
  intro i s hs t ht p q hp hq
  exact le_of_not_gt fun hw => hf ⟨i,s,hs,t,ht,p,q,hp,hq,hw⟩

variable {G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (November.source G)} {run : Construction (November.source G)}

theorem short_scale (hr : run.Realizes B) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      ∀ h : ℕ, ∀ [NeZero h], ((2*h:ℕ):ℝ) ≤ a * (run.family.denominator N).val →
      Witness run.family.haar (run.family.beta N p) h := by
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  obtain ⟨a,ha,he⟩ := no_early_test hr
  refine ⟨a,ha,?_⟩
  filter_upwards [he] with p hp
  filter_upwards [hp] with N hn h hh hl
  have hh' := NeZero.ne h
  exact witness (lt_of_not_ge fun hs => hn ⟨2*h,by omega,hl,hs⟩)

theorem target_of_plaquettes
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧
        ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
          ∃ h : ℕ+, ((2*h.val:ℕ):ℝ) ≤ K * (run.family.denominator N).val ∧
            Small run.family.haar (run.family.beta N p) h.val) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_window
  intro G hG
  obtain ⟨B,run,hr,K,hK,h⟩ := input G hG
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  refine ⟨B,run,hr,K,hK,direct (h.mono fun p hp => hp.mono ?_)⟩
  rintro N ⟨m,hm,hb⟩
  exact ⟨2*m.val,Nat.le_mul_of_pos_right _ m.property,hm,small_test _ _ hb⟩

end Seam
