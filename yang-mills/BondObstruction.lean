import BondWitness
import BondMixture
import BondPack
import BondPower

/-! No uniformly bounded number of nonnegative terms invariant under
predetermined cuts can work in the running regime. The lower bound
allows different cuts, arbitrary continuous weights and L¹ error. -/
noncomputable section
namespace Bond
open Slice MeasureTheory Filter YangMills YangMills.Wilson
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure]

theorem lower (β : ℝ) (h : ℕ+) (i : Fin 4) {I : Type} [Fintype I]
    {u : I → Twins g (shape h i) → ℝ} (hu : ∀ j, Piecewise h (u j)) (hn : ∀ j z, 0 ≤ u j z)
    {k : ℝ} (hk : 0 ≤ k) (F : ℝ → ℝ) (hc : Continuous F)
    (hb : ∀ t, 0 ≤ t → 0 ≤ F t ∧ F t ≤ 1) (ht : ∀ t, 0 ≤ t → 1 - k*t ≤ F t) :
    1 - (Fintype.card I:ℝ) * (k * Orbit.density μ (shape h i) β +
      ∫ v, F (Mirror.w v) ∂μ) ≤ error μ β (fun z => ∑ j, u j z) := by
  choose f hf hf' h0 hm using fun j => witness μ β h i (hu j) hk F hc hb ht
  let l := shape h i
  let Z := (Rect.normalizer μ l β)^2
  let d := k * Orbit.density μ l β + ∫ v, F (Mirror.w v) ∂μ
  have he := mixture (prior₂ g l μ) (density_cont g l β)
    (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    u f (fun j => (hu j).1) hn hf hf' h0
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun j _ => hm j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [error,le_div_iff₀ (sq_pos_of_pos (Rect.positive μ β _))]
  refine le_trans ?_ he
  rw [density_integral]
  calc
    (1 - (Fintype.card I:ℝ)*d) * Z = Z - (Fintype.card I:ℝ)*(Z*d) := by ring
    _ ≤ _ := sub_le_sub_left hsum _

theorem complexity (hg : g.IsSimple) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ β ≥ 1, ∀ (h : ℕ+) (i : Fin 4)
      {I : Type} [Fintype I] {u : I → Twins g (shape h i) → ℝ},
      (∀ j, Piecewise h (u j)) → (∀ j z, 0 ≤ u j z) →
      error μ β (fun z => ∑ j, u j z) ≤ 1/2 →
      β ≤ 64 * (Fintype.card I:ℝ)^3 * (A + B * Real.log β) := by
  obtain ⟨C,hC,hv⟩ := tent_haar μ hg
  obtain ⟨A,B,hA,hB,hq⟩ := power μ hC
  refine ⟨A,B,hA,hB,?_⟩
  intro β hb h i I _ u hu hn he
  have hp := zero_lt_one.trans_le hb
  have hl := Real.log_nonneg hb
  let d := (A + B * Real.log β) / β
  have hd : 0 ≤ d := by unfold d; positivity
  suffices 1 ≤ 64 * (Fintype.card I:ℝ)^3 * d by
    unfold d at this
    rw [← mul_div_assoc,le_div_iff₀ hp,one_mul] at this
    exact this
  apply optimize he hd
  intro n
  have hk : 0 ≤ C * (n.val:ℝ)^2 := by positivity
  refine le_trans ?_ (lower μ β h i hu hn hk (tent _) (tent_cont _)
    (fun _ ht => tent_bounds hk ht) (fun _ _ => le_max_right _ _))
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add _ (hv n)
  rw [mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq β hb (shape h i)) (sq_nonneg _)

end Bond
