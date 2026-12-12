import OrbitHard
import MirrorBarrier

/-! Iterating the uniform bulk estimate at successive doublings of
the bare coupling produces any fixed extensive loss in log partition. -/
noncomputable section
namespace Orbit
open YangMills (GaugeGroup)
open MeasureTheory Filter
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem cooling (hg : g.IsSimple) (n : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ l : Rect.Size, (∀ a, 2 ≤ (l a).val) →
      ((n:ℝ)/(2*Mirror.factor)) * Fintype.card (Rect.Site l) ≤
        Real.log (Rect.normalizer μ l β) - Real.log (Rect.normalizer μ l (2^n*β)) := by
  induction n with
  | zero =>
    filter_upwards with β l _
    simp
  | succ n ih =>
    have ht : Tendsto (fun β : ℝ => 2*β) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
    filter_upwards [ht.eventually (Mirror.bulk μ hg), ht.eventually ih] with β h hi l hl
    have hs := h l hl (1/2) (by norm_num)
    rw [show 2*β - 1/2*(2*β) = β by ring] at hs
    rw [pow_succ, mul_assoc (2^n : ℝ) 2 β]
    calc
      _ = (1/2)*((Fintype.card (Rect.Site l):ℝ) / Mirror.factor) +
          ((n:ℝ)/(2*Mirror.factor)) * Fintype.card (Rect.Site l) := by
        push_cast
        ring
      _ ≤ _ := (add_le_add hs (hi l hl)).trans_eq (by ring)

theorem cold_comparison (hg : g.IsSimple) (M : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ β : ℝ in atTop, ∀ l : Rect.Size, (∀ a, 2 ≤ (l a).val) →
      M * Fintype.card (Rect.Site l) ≤ Real.log (Rect.normalizer μ l β) -
        Real.log (Rect.normalizer μ l (K*β)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (M * (2*Mirror.factor))
  have hm : M ≤ (n:ℝ)/(2*Mirror.factor) :=
    (le_div_iff₀ (mul_pos (by norm_num) Mirror.factor_pos)).mpr hn.le
  refine ⟨2^n, one_le_pow₀ (by norm_num), ?_⟩
  filter_upwards [cooling μ hg n] with β hb l hl
  exact (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans (hb l hl)

end Orbit
