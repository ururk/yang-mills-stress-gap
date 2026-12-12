import OrbitHard
import OrbitScale
import OrbitRate

/-! The entire high-action tail has exponentially small relative mass in
the number of sites, even as the permitted action per site tends to zero. -/
noncomputable section
namespace Orbit
open MeasureTheory Filter
open YangMills (GaugeGroup)
open scoped WilsonCut Topology

def tail (β : ℝ) (l : Rect.Size) :=
  Real.exp (-(Real.sqrt β / 2) * Fintype.card (Rect.Site l))

theorem tail_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ l : Rect.Size, tail β l < ε := by
  have hs : Tendsto (fun β : ℝ => -(Real.sqrt β / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [(Real.tendsto_exp_atBot.comp hs).eventually (gt_mem_nhds he)] with β hb l
  have hv : 1 ≤ (Fintype.card (Rect.Site l):ℝ) := by
    exact_mod_cast (Fintype.card_pos (α:=Rect.Site l))
  apply lt_of_le_of_lt _ hb
  apply Real.exp_le_exp.mpr
  change -(Real.sqrt β/2) * _ ≤ -(Real.sqrt β/2)
  exact (mul_le_mul_of_nonpos_left hv (neg_nonpos.mpr (by positivity))).trans_eq (mul_one _)

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem negligible :
    ∀ᶠ β : ℝ in atTop, ∀ l : Rect.Size,
      0 < restrictZ μ l β (width β) ∧
      0 ≤ Rect.normalizer μ l β - restrictZ μ l β (width β) ∧
      Rect.normalizer μ l β - restrictZ μ l β (width β) ≤ tail β l * Rect.normalizer μ l β ∧
      0 ≤ Real.log (Rect.normalizer μ l β) - Real.log (restrictZ μ l β (width β)) ∧
      Real.log (Rect.normalizer μ l β) - Real.log (restrictZ μ l β (width β)) ≤ 2 * tail β l := by
  obtain ⟨A,B,_,_,hp⟩ := rate μ
  have h0 : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [eventually_ge_atTop (1:ℝ), (over_sqrt A B).eventually (gt_mem_nhds h0),
    tail_uniform h0] with β hb ha he l
  have hβ := zero_lt_one.trans_le hb
  have hs := Real.sqrt_pos.mpr hβ
  have hu := (div_lt_iff₀ hs).mp ha
  have hw : β * width β = Real.sqrt β := by
    rw [width,← div_eq_mul_inv,div_eq_iff hs.ne',← sq,Real.sq_sqrt hβ.le]
  have ht : Real.exp ((A+B*Real.log β - β*width β) * Fintype.card (Rect.Site l))
      ≤ tail β l := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [hw,hu]
  have hz := hp β hb l
  obtain ⟨hp0,hl,hu'⟩ := hard_log μ l hβ.le hz (ht.trans (he l).le)
  obtain ⟨hl',hm⟩ := hard (δ:=width β) μ l hβ.le hz
  exact ⟨hp0,hl',hm.trans (mul_le_mul_of_nonneg_right ht (Rect.positive μ β _).le),
    hl,hu'.trans (mul_le_mul_of_nonneg_left ht (by norm_num))⟩

end Orbit
