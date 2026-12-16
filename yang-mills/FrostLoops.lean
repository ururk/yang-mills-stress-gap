import FrostAverages
import FrostLocal
import FrostRibbon

/-! A joint bound on thin rectangular holonomies at growing lattice
lengths. Disjointness is required of their face sets only. -/
noncomputable section
namespace Frost
open MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

def large (k : ℕ) (r : Finset (Rect.Site l)) (δ : ℝ) : Set (Rect.Configuration g l) :=
  {U | ∀ x ∈ r, δ ≤ Mirror.w (ribbon k x U)}

theorem large_closed (g : GaugeGroup) (k : ℕ) (r : Finset (Rect.Site l)) (δ : ℝ) :
    IsClosed (large (g:=g) k r δ) := by
  simp only [large,Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le continuous_const (ribbon_cost_cont g k x)

theorem large_invariant (k : ℕ) (r : Finset (Rect.Site l)) (δ : ℝ)
    (σ : Rect.Site l → g.image) (U : Rect.Configuration g l) :
    Orbit.act σ U ∈ large k r δ ↔ U ∈ large k r δ := by
  simp only [large,Set.mem_ofPred_eq,ribbon_gauge]

variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem ribbon_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ β ≥ 1, ∀ (l : Rect.Size), (∀ a, Even (l a).val) →
      Real.log β ≤ (l timeAxis).val → ∀ k : ℕ, 0 < k → k ≤ (l 1).val →
      ∀ (r : Finset (Rect.Site l)), (↑r : Set (Rect.Site l)).PairwiseDisjoint (strip k) →
      ∀ δ : ℝ, (k:ℝ)^2 ≤ β*δ/(16*K) →
      Orbit.expect μ β ((large k r δ).indicator (fun _ => (1:ℝ))) ≤
        Real.exp (-(r.card:ℝ)*β*δ/(16*k)) := by
  obtain ⟨K,hK,hk⟩ := budget μ
  refine ⟨K,hK,?_⟩
  intro β hb l hl ht k hp hs r hd δ hδ
  refine block_small μ hK hk hb hl ht r (strip k) (fun x _ => (strip_card k x hs).le)
    hd δ ?_ hp hδ
  intro U hU x hx
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp),mul_comm]
  exact (hU x hx).trans (ribbon_le k x U hs)

theorem ribbon_mean {β K : ℝ} (hk : Budget μ K) (hb : 1 ≤ β)
    (ht : Real.log β ≤ (l timeAxis).val) (k : ℕ) (x : Rect.Site l) (hs : k ≤ (l 1).val) :
    β * Orbit.expect μ β (fun U => Mirror.w (ribbon k x U)) ≤ 2*K*(k:ℝ)^2 := by
  have ht' := density_bound μ hk hb l ht
  have hc : Continuous (fun U : Rect.Configuration g l =>
      ∑ p ∈ strip k x, Seam.observable p U) :=
    continuous_finsetSum _ fun p _ => Seam.observable_cont g p
  have he : Orbit.expect μ β (fun U => Mirror.w (ribbon k x U)) ≤
      Orbit.expect μ β (fun U => (k:ℝ) * ∑ p ∈ strip k x, Seam.observable p U) := by
    apply div_le_div_of_nonneg_right _ (Rect.positive μ β l).le
    have hw := Seam.base_cont g l β
    exact integral_mono (Slice.compact_int (hw.mul (ribbon_cost_cont g k x)))
      (Slice.compact_int (hw.mul (continuous_const.mul hc)))
      (fun U => mul_le_mul_of_nonneg_left (ribbon_le k x U hs) (Real.exp_pos _).le)
  rw [expect_scale,expect_sum μ β _ Seam.observable (Seam.observable_cont g)] at he
  have hj (p : Seam.Face l) : Orbit.expect μ β (Seam.observable p) ≤ Orbit.density μ l β := by
    rw [Orbit.expect,div_le_iff₀ (Rect.positive μ β l),mul_comm]
    exact Bond.single_mean μ β p
  have hh := Finset.sum_le_sum (s:=strip k x) (fun p _ => hj p)
  rw [Finset.sum_const,nsmul_eq_mul,strip_card k x hs] at hh
  refine (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))) (zero_le_one.trans hb)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right ht' (sq_nonneg (k:ℝ))]

end Frost
