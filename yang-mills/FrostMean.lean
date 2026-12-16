import FrostBudget
import FrostDoubling
import FrostFloor
import FrostLayers
import OrbitMean

/-! Uniform control of a dyadic change of coupling and the rescaled
mean energy. The box only needs a sufficiently long time direction. -/
noncomputable section
namespace Frost
open MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped Classical WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem budget : ∃ K : ℝ, 0 < K ∧ Budget μ K := by
  obtain ⟨C,hc,hd⟩ := doubling μ
  exact budget_of_comparison μ hc hd (fun _ hb => floor_bound μ (zero_le_one.trans hb))

theorem price {K β : ℝ} (hk : Budget μ K) (hb : 1 ≤ β)
    (l : Rect.Size) (ht : Real.log β ≤ (l timeAxis).val) :
    Real.log (Rect.normalizer μ l (β/2)) - Real.log (Rect.normalizer μ l β) ≤
      K * Fintype.card (Rect.Site l) :=
  half_price μ hk hb l ht (layers μ (half_pos (zero_lt_one.trans_le hb)).le l)

theorem density_bound {K β : ℝ} (hk : Budget μ K) (hb : 1 ≤ β)
    (l : Rect.Size) (ht : Real.log β ≤ (l timeAxis).val) :
    β / 2 * Orbit.density μ l β ≤ K := by
  have hi := Mirror.entropy (Rect.prior g l μ) (Rect.continuous_energy g l) β
    (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [show β - 1/2 * β = β/2 by ring] at hi
  have hm := hi.trans (price μ hk hb l ht)
  simp only [mul_left_comm _ β, integral_const_mul] at hm
  have hv : 0 < (Fintype.card (Rect.Site l):ℝ) := by positivity
  rw [Orbit.density,← mul_div_assoc,div_le_iff₀ hv,← mul_div_assoc]
  unfold Rect.normalizer
  convert hm using 2
  ring

end Frost
