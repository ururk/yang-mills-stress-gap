import OrbitPacking
import OrbitBall

/-! The weak-coupling cost per site grows at most logarithmically,
with constants independent of the rectangular box. -/
noncomputable section
namespace Orbit
open MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut

theorem rate {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ β ≥ 1, ∀ l : Rect.Size,
      -(C + D * Real.log β) * Fintype.card (Rect.Site l) ≤ Real.log (Rect.normalizer μ l β) := by
  obtain ⟨c,hc,d,hball⟩ := power_ball μ
  have hc1 : c ≤ 1 := by
    have h := hball 1 zero_lt_one le_rfl
    rw [one_pow, mul_one] at h
    exact h.trans (by simp)
  refine ⟨96 - 4 * Real.log c, 4 * d, ?_, by positivity, ?_⟩
  · linarith only [Real.log_nonpos hc.le hc1]
  intro β hβ l
  have hb := zero_lt_one.trans_le hβ
  have hv := hball β⁻¹ (inv_pos.mpr hb) (inv_le_one_of_one_le₀ hβ)
  have hl := Real.log_le_log (by positivity) hv
  rw [Real.log_mul hc.ne' (by positivity), Real.log_pow, Real.log_inv] at hl
  have hδ : 0 < 96 / β := by positivity
  have hp := explicit_patch μ hδ l β hb.le
  rw [show 96 / β / 96 = β⁻¹ by field_simp,
    show β * (96 / β) = 96 by field_simp] at hp
  apply le_trans _ hp
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hl]

end Orbit
