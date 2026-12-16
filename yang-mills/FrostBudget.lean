import FrostLog

/-! Account for the powers of the one-link integral missing from a
box cut open in one direction. At most a bounded price per site remains
when the cut direction has length at least log β. -/
noncomputable section
namespace Frost
open MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped Classical WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image)

/-- A bound valid both for the opened normalizer and the entropy trial. -/
def Budget (K : ℝ) : Prop :=
  ∀ β ≥ 1, ∀ (l : Rect.Size) (L n : ℕ), 1 ≤ L → L ≤ Fintype.card (Rect.Site l) →
    Real.log β ≤ L → (3*Fintype.card (Rect.Site l) - n)*L ≤ 3*Fintype.card (Rect.Site l) →
    n ≤ 3*Fintype.card (Rect.Site l) →
    (n:ℝ)*Real.log (z μ (β/2)) - Real.log (Rect.normalizer μ l β) ≤
      K * Fintype.card (Rect.Site l)

private theorem account {a b c u v w V L n : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hn : 0 ≤ n) (hn' : n ≤ 3*V)
    (hv : (3*V+1-n)*L ≤ 4*V)
    (hr : u ≤ c + v) (hs : -v ≤ (a+b)*L) (ht : (3*V+1)*v ≤ w) :
    n*u-w ≤ (3*c+4*(a+b))*V := by
  have hi : 0 ≤ 3*V+1-n := by linarith only [hn']
  have h := mul_le_mul_of_nonneg_left hs hi
  linarith only [ht,mul_le_mul_of_nonneg_left hr hn,h,
    mul_le_mul_of_nonneg_right hn' hc,mul_le_mul_of_nonneg_right hv (show 0 ≤ a+b by positivity)]

variable [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem budget_of_comparison {C : ℝ} (hc : 1 ≤ C)
    (hd : ∀ β ≥ 1, z μ (β/2) ≤ C * z μ (24*β))
    (hf : ∀ β ≥ 1, ∀ l : Rect.Size, z μ (24*β)^(3*Fintype.card (Rect.Site l)+1) ≤
      Rect.normalizer μ l β) :
    ∃ K : ℝ, 0 < K ∧ Budget μ K := by
  obtain ⟨a,b,ha,hb,hz⟩ := log_z μ
  have hc' := Real.log_nonneg hc
  refine ⟨3*Real.log C+4*(a+b),by positivity,?_⟩
  intro β hβ l L n hl hV ht hn hn'
  have he := Real.log_le_log (z_pos μ _) (hd β hβ)
  rw [Real.log_mul (zero_lt_one.trans_le hc).ne' (z_pos μ _).ne'] at he
  have hs := Real.log_le_log (pow_pos (z_pos μ _) _) (hf β hβ l)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hs
  have hm : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hj : (n:ℝ) ≤ 3 * (Fintype.card (Rect.Site l):ℝ) := by exact_mod_cast hn'
  refine account ha hb hc' (Nat.cast_nonneg _) hj (residue hV hn hn').1 he ?_ hs
  linarith only [hz β hβ,mul_le_mul_of_nonneg_left ht hb,mul_le_mul_of_nonneg_left hm ha.le]

variable {K : ℝ}

omit [μ.IsHaarMeasure] in
theorem half_price (hk : Budget μ K) {β : ℝ} (hb : 1 ≤ β) (l : Rect.Size)
    (ht : Real.log β ≤ (l timeAxis).val)
    (hu : ∃ n : ℕ, (3*Fintype.card (Rect.Site l) - n) * (l timeAxis).val ≤
      3*Fintype.card (Rect.Site l) ∧ n ≤ 3*Fintype.card (Rect.Site l) ∧
      Rect.normalizer μ l (β/2) ≤ (z μ (β/2))^n) :
    Real.log (Rect.normalizer μ l (β/2)) - Real.log (Rect.normalizer μ l β) ≤
      K * Fintype.card (Rect.Site l) := by
  obtain ⟨n,hn,hn',he⟩ := hu
  have hp := Real.log_le_log (Rect.positive μ _ _) he
  rw [Real.log_pow] at hp
  exact (sub_le_sub hp le_rfl).trans (hk β hb l _ n (l timeAxis).property (time_le l) ht hn hn')

end Frost
