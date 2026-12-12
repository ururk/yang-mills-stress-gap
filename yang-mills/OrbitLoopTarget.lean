import OrbitLoops

/-! A sufficient test with all tree pins set to identity. The two
orders range only over the links left after the tree is removed. -/
noncomputable section
namespace Orbit
open scoped WilsonCut
open YangMills YangMills.Wilson MeasureTheory Filter Physical Slice

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ) (h : ℕ+)

def LoopTest : Prop :=
  ∀ i : Fin 4, ∃ T ⊆ boundary h i, Fixable T ∧
    (boundary h i \ T).card = 128 * 2^i.val * h.val^3 + 1 ∧
    ∃ e f : Fin (boundary h i \ T).card ≃ ↥(boundary h i \ T),
    total μ (joint (trim T (amplitude μ β h i)))
      (enumerate _ e) (enumerate _ f) ≤ 1/30000

theorem loop_test [μ.IsHaarMeasure] (ht : LoopTest μ β h) :
    Physical.drop μ β (2*h.val) ≤ 1/1000 := by
  apply info_test μ β h
  intro i
  obtain ⟨T,_,hf,_,e,f,he⟩ := ht i
  exact (trim_bound μ β h i hf (enumerate _ e) (enumerate _ f)).trans he

theorem target_of_loops
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧
        ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
          ∃ d : ℕ+, ((2*d.val:ℕ):ℝ) ≤ K * (run.family.denominator N).val ∧
            @LoopTest _ run.family.haar run.family.probability (run.family.beta N p) d) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_window
  intro G hG
  obtain ⟨B,run,hr,K,hK,h⟩ := input G hG
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  refine ⟨B,run,hr,K,hK,direct (h.mono fun p hp => hp.mono ?_)⟩
  rintro N ⟨m,hm,hb⟩
  exact ⟨2*m.val,Nat.le_mul_of_pos_right _ m.property,hm,loop_test _ _ _ hb⟩

end Orbit
