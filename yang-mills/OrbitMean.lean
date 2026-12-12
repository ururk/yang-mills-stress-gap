import OrbitBase
import MirrorEntropy

/-! The entropy bound controls mean Wilson energy per site. A lower
bound on the normalizer then gives uniform decay at large coupling. -/
noncomputable section
namespace Orbit
open MeasureTheory Filter
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image)

def density (l : Rect.Size) (β : ℝ) :=
  (∫ U : Rect.Configuration g l, Real.exp (-β * Rect.wilsonEnergy U) * Rect.wilsonEnergy U
    ∂(Rect.prior g l μ)) / Rect.normalizer μ l β / Fintype.card (Rect.Site l)

variable [IsProbabilityMeasure μ]

theorem mean_le (l : Rect.Size) (β : ℝ) :
    β * density μ l β ≤ -Real.log (Rect.normalizer μ l β) / Fintype.card (Rect.Site l) := by
  have hi := Mirror.entropy (Rect.prior g l μ) (Rect.continuous_energy g l) β
    (show (0:ℝ) ≤ 1 by norm_num)
  simp only [one_mul, sub_self, neg_zero, zero_mul, Real.exp_zero, integral_const,
    probReal_univ, one_smul, Real.log_one, zero_sub,
    mul_left_comm _ β, integral_const_mul] at hi
  rw [density, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)

theorem small_mean (hp : ∀ {δ : ℝ}, 0 < δ → ∃ c : ℝ, 0 ≤ c ∧
    ∀ (l : Rect.Size) (β : ℝ), 0 ≤ β →
      -(β*δ+c) * Fintype.card (Rect.Site l) ≤ Real.log (Rect.normalizer μ l β)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ l : Rect.Size, density μ l β < ε := by
  intro ε hε
  obtain ⟨c,hc,he⟩ := hp (half_pos hε)
  filter_upwards [eventually_gt_atTop (c / (ε/2))] with β hβ l
  have hpos := lt_of_le_of_lt (div_nonneg hc (half_pos hε).le) hβ
  have hv : 0 < (Fintype.card (Rect.Site l) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Rect.Site l))
  apply lt_of_mul_lt_mul_left _ hpos.le
  refine (mean_le μ l β).trans_lt ?_
  rw [div_lt_iff₀ hv]
  have ht := (div_lt_iff₀ (half_pos hε)).mp hβ
  linarith only [he l β hpos.le, mul_lt_mul_of_pos_right ht hv]

end Orbit
