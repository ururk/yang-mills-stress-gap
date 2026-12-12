import BondAttain
import BondOptimal
import BondConnection

/-! The normalized L¹ norm of the odd projection is exactly the best
signed error. It lies between the affinity deficit and the probability
of an active connection. -/
noncomputable section
namespace Bond
open Slice MeasureTheory Filter YangMills YangMills.Wilson
open scoped WilsonCut Classical

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) (h : ℕ+) (i : Fin 4)

def cost :=
  (∫ z, |project (level (3*h.val)) (level h.val) (density β) z|
    ∂prior₂ g (shape h i) μ) / (Rect.normalizer μ (shape h i) β)^2

omit [IsProbabilityMeasure μ] in
theorem minimum :
    ∃ (I : Type) (_ : Fintype I) (u : I → Twins g (shape h i) → ℝ),
      (∀ j, Piecewise h (u j)) ∧ error μ β (fun z => ∑ j, u j z) = cost μ β h i := by
  obtain ⟨I,hI,u,hu,he⟩ := attain h (density β) (density_cont g (shape h i) β)
  exact ⟨I,hI,u,hu,by simp only [cost, error, he]⟩

theorem approx_iff : Approx μ β h i ↔ cost μ β h i ≤ 1/60001 := by
  constructor
  · rintro ⟨I,hI,u,hu,he⟩
    exact (optimal μ β h hu).trans he
  intro he
  obtain ⟨I,hI,u,hu,hu'⟩ := minimum μ β h i
  exact ⟨I,hI,u,hu,hu'.trans_le he⟩

theorem cost_le : cost μ β h i ≤ connection μ β h i := by
  let s := Finset.univ.filter (good (l:=shape h i) h)
  let u (j : ↥s) : Twins g (shape h i) → ℝ := term β j.val
  have hu (j : ↥s) : Piecewise h (u j) := by
    obtain ⟨P,ha,hb,hp⟩ := (Finset.mem_filter.mp j.property).2
    exact ⟨term_cont _ _,P,⟨ha,hb⟩,term_flip β hp⟩
  have he := optimal μ β h hu
  have hs : (fun z => ∑ j, u j z) = separated β h := by
    funext z
    exact Finset.sum_attach s (fun j => term β j z)
  rw [hs] at he
  exact he

theorem deficit [μ.IsHaarMeasure] : 1 - score μ β h i ≤ cost μ β h i := by
  obtain ⟨I,hI,u,hu,he⟩ := minimum μ β h i
  rw [← he]
  exact comparison μ β h i (continuous_finsetSum _ (fun j _ => (hu j).1))
    (sum_cancels μ (shape_time h i) hu)

def Test (C : WilsonFamily g) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop, ∃ d : ℕ+,
    (2:ℝ) * d.val ≤ K * (C.denominator N).val ∧
      ∀ j, cost C.haar (C.beta N p) d j ≤ 1/60001

theorem test_iff (C : WilsonFamily g) : Test C ↔ Window C := by
  let _ := C.probability
  simp only [Test, Window, approx_iff]

theorem too_short {G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (November.source G)} {run : Construction (November.source G)}
    (hr : run.Realizes B) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ d : ℕ+,
      (2:ℝ) * d.val ≤ a * (run.family.denominator N).val →
        ∃ j, 1/60001 < cost run.family.haar (run.family.beta N p) d j := by
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  obtain ⟨a,ha,he⟩ := Physical.no_early_test hr
  refine ⟨a,ha,he.mono fun p hp => hp.mono ?_⟩
  intro N hN d hd
  by_contra! hm
  exact hN ⟨_,Nat.le_mul_of_pos_right 2 d.property,by push_cast; exact hd,
    criterion _ _ d (fun j => (approx_iff _ _ _ _).mpr (hm j))⟩

theorem target_of_projection
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧ Test run.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target
  intro G hG
  obtain ⟨B,run,hr,ht⟩ := input G hG
  exact ⟨B,run,hr,(test_iff _).mp ht⟩

end Bond
