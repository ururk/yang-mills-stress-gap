import SliceLocalTarget

/-! Allow the bounds on the two-link responses to vary along the
two reveal orders. A single sum of squares controls each box. -/
noncomputable section
namespace Slice
open scoped WilsonCut
open YangMills YangMills.Wilson MeasureTheory Filter Physical

variable {g : GaugeGroup} (μ : Measure g.image) (β : ℝ) (h : ℕ+)

def Budget : Prop :=
  ∀ i : Fin 4, ∃ e f : Listing h i, ∃ d : ℕ → ℕ → ℝ,
    Weak μ β h i (path e) (path f) d ∧
    (∑ j ∈ Finset.range (boundary h i).card,
      ∑ k ∈ Finset.range (boundary h i).card, (d j k)^2) ≤ 1/60000

/-- A row sum and a pointwise bound control the squared responses.
The statement includes empty arrays. -/
theorem row_square {n : ℕ} {d : ℕ → ℕ → ℝ} {R M : ℝ}
    (hd : ∀ j < n, ∀ k < n, 0 ≤ d j k ∧ d j k ≤ M)
    (hr : ∀ j < n, (∑ k ∈ Finset.range n, d j k) ≤ R) :
    (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, (d j k)^2) ≤ (n:ℝ)*R*M := by
  calc
    _ ≤ ∑ _j ∈ Finset.range n, R*M := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hM := (hd j hj' j hj').1.trans (hd j hj' j hj').2
      apply le_trans _ (mul_le_mul_of_nonneg_right (hr j hj') hM)
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨h0, h1⟩ := hd j hj' k (Finset.mem_range.mp hk)
      rw [sq]
      exact mul_le_mul_of_nonneg_left h1 h0
    _ = _ := by simp [mul_assoc]

theorem budget_of_rows (hr : ∀ i : Fin 4, ∃ e f : Listing h i, ∃ d : ℕ → ℕ → ℝ, ∃ R M : ℝ,
    Weak μ β h i (path e) (path f) d ∧
    (∀ j < (boundary h i).card, ∀ k < (boundary h i).card, 0 ≤ d j k ∧ d j k ≤ M) ∧
    (∀ j < (boundary h i).card, (∑ k ∈ Finset.range (boundary h i).card, d j k) ≤ R) ∧
    ((boundary h i).card:ℝ)*R*M ≤ 1/60000) : Budget μ β h := by
  intro i
  obtain ⟨e,f,d,R,M,hw,hd,hR,hM⟩ := hr i
  exact ⟨e,f,d,hw,(row_square hd hR).trans hM⟩

theorem budget_test [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hb : Budget μ β h) : Physical.drop μ β (2*h.val) ≤ 1/1000 := by
  apply info_test μ β h
  intro i
  obtain ⟨e,f,d,hw,hd⟩ := hb i
  refine (sum_square μ β h i (path e) (path f) hw).trans ?_
  exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

theorem target_of_budget
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧
        ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
          ∃ d : ℕ+, ((2*d.val:ℕ):ℝ) ≤ K * (run.family.denominator N).val ∧
            Budget run.family.haar (run.family.beta N p) d) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_window
  intro G hG
  obtain ⟨B,run,hr,K,hK,h⟩ := input G hG
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  refine ⟨B,run,hr,K,hK,direct (h.mono fun p hp => hp.mono ?_)⟩
  rintro N ⟨m,hm,hb⟩
  exact ⟨2*m.val,Nat.le_mul_of_pos_right _ m.property,hm,budget_test _ _ _ hb⟩

end Slice
