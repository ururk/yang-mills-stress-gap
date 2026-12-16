import FrostTilt
import FrostMean

/-! Uniform tails at the natural single-face scale, and a joint
large-deviation bound for any disjoint family of finite face sets. -/
noncomputable section
namespace Frost
open MeasureTheory Finset
open YangMills (GaugeGroup timeAxis)
open scoped Classical WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem scaled_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ β ≥ 1, ∀ l : Rect.Size, (∀ a, Even (l a).val) →
      Real.log β ≤ (l timeAxis).val → ∀ M ≥ 0, ∀ S : Finset (Seam.Face l),
      Orbit.expect μ β ((Chess.faceEvent ((C+M)/β) S).indicator (fun _ => (1:ℝ))) ≤
        Real.exp (-M/8)^S.card := by
  obtain ⟨K,hK,hk⟩ := budget μ
  refine ⟨8*K,by positivity,?_⟩
  intro β hb l hl ht M _ S
  have hβ := zero_lt_one.trans_le hb
  have he : K - β / 8 * ((8*K+M)/β) = -M/8 := by field_simp; ring
  simpa only [he] using face_tail μ β K hβ.le hl (price μ hk hb l ht) ((8*K+M)/β) S

variable {K β : ℝ} {l : Rect.Size} {I : Type*} {k : ℕ}

theorem block_tail (hK : 0 < K) (hk : Budget μ K) (hb : 1 ≤ β)
    (hl : ∀ a, Even (l a).val) (ht : Real.log β ≤ (l timeAxis).val)
    (r : Finset I) (B : I → Finset (Seam.Face l)) (hsize : ∀ i ∈ r, (B i).card ≤ k)
    (hd : (↑r : Set I).PairwiseDisjoint B) (δ : ℝ)
    {E : Set (Rect.Configuration g l)}
    (hs : ∀ U ∈ E, ∀ i ∈ r, δ / (k:ℝ) ≤ ∑ p ∈ B i, Seam.observable p U) :
    Orbit.expect μ β (E.indicator (fun _ => (1:ℝ))) ≤
      Real.exp ((r.card:ℝ) * ((k:ℝ)*K - β*δ/(8*k))) := by
  have he (U : Rect.Configuration g l) (hU : U ∈ E) :
      (r.card:ℝ) * (δ / k) ≤ ∑ p ∈ r.biUnion B, Seam.observable p U := by
    rw [sum_biUnion hd]
    calc
      _ = ∑ _ ∈ r, δ / (k:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (hs U hU)
  refine (event_tail μ β K (zero_le_one.trans hb) hl (price μ hk hb l ht) (r.biUnion B)
    _ he).trans (Real.exp_le_exp.mpr ?_)
  have ha : ((r.biUnion B).card:ℝ) ≤ (r.card:ℝ) * k := by
    exact_mod_cast card_biUnion_le_card_mul r B k hsize
  exact (sub_le_sub (mul_le_mul_of_nonneg_right ha hK.le) le_rfl).trans_eq (by ring)

theorem block_small (hK : 0 < K) (hk : Budget μ K) (hb : 1 ≤ β)
    (hl : ∀ a, Even (l a).val) (ht : Real.log β ≤ (l timeAxis).val)
    (r : Finset I) (B : I → Finset (Seam.Face l)) (hsize : ∀ i ∈ r, (B i).card ≤ k)
    (hd : (↑r : Set I).PairwiseDisjoint B) (δ : ℝ)
    {E : Set (Rect.Configuration g l)}
    (hs : ∀ U ∈ E, ∀ i ∈ r, δ / (k:ℝ) ≤ ∑ p ∈ B i, Seam.observable p U)
    (hkpos : 0 < k) (htiny : (k:ℝ)^2 ≤ β*δ/(16*K)) :
    Orbit.expect μ β (E.indicator (fun _ => (1:ℝ))) ≤
      Real.exp (-(r.card:ℝ) * β * δ / (16*k)) := by
  refine (block_tail μ hK hk hb hl ht r B hsize hd δ hs).trans (Real.exp_le_exp.mpr ?_)
  have hin : (k:ℝ) * K ≤ β*δ / (16*k) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ (by positivity : 0 < 16*K)).mp htiny]
  rw [show -(r.card:ℝ) * β * δ / (16*k) = r.card * (-(β*δ / (16*k))) by ring]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (sub_le_sub hin le_rfl).trans_eq (by ring)

end Frost
