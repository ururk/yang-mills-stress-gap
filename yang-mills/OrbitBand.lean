import OrbitTail

/-! Both endpoints of the action-density band tend to zero. After
multiplication by the coupling the lower endpoint tends to zero
and the upper endpoint grows faster than the logarithm. -/
noncomputable section
namespace Orbit
open MeasureTheory Filter
open YangMills (GaugeGroup)
open scoped Topology WilsonCut

def bottom (β : ℝ) := (Real.log β)⁻¹ / β
def top (β : ℝ) := (Real.log β)^2 / β

theorem bottom_scaled :
    Tendsto (fun β : ℝ => β * bottom β) atTop (𝓝 0) := by
  refine Real.tendsto_log_atTop.inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
  exact (mul_div_cancel₀ _ hb.ne').symm

theorem top_zero : Tendsto top atTop (𝓝 0) := by
  have h := (over_sqrt 0 1).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with β hb
  simp only [top,one_mul,zero_add,div_pow,Real.sq_sqrt hb]

theorem band_order : ∀ᶠ β : ℝ in atTop, 0 < bottom β ∧ bottom β ≤ top β := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with β hb hl
  have hp := zero_lt_one.trans_le hl
  exact ⟨div_pos (inv_pos.mpr hp) hb,div_le_div_of_nonneg_right
    ((inv_le_one_of_one_le₀ hl).trans (one_le_pow₀ hl)) hb.le⟩

theorem upper_margin (A B M : ℝ) :
    ∀ᶠ β : ℝ in atTop, A+B*Real.log β-β*top β ≤ -M := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 0 (B+1))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (A+M))] with β hb h h'
  obtain ⟨h0,h1⟩ := max_le_iff.mp h
  rw [top,mul_div_cancel₀ _ hb.ne']
  linarith only [h',mul_le_mul_of_nonneg_right h1 h0]

def suppression (M : ℝ) (l : Rect.Size) :=
  Real.exp (-M * Fintype.card (Rect.Site l))

theorem suppression_le {M : ℝ} (hm : 0 ≤ M) (l : Rect.Size) :
    suppression M l ≤ Real.exp (-M) := by
  have hv : 1 ≤ (Fintype.card (Rect.Site l):ℝ) := by
    exact_mod_cast (Fintype.card_pos (α:=Rect.Site l))
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonpos_left hv (neg_nonpos.mpr hm)).trans_eq (mul_one _))

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem above_band (M : ℝ) :
    ∀ᶠ β : ℝ in atTop, ∀ l : Rect.Size,
      Rect.normalizer μ l β - restrictZ μ l β (top β) ≤
        suppression M l * Rect.normalizer μ l β := by
  obtain ⟨A,B,_,_,h⟩ := rate μ
  filter_upwards [eventually_ge_atTop (1:ℝ),upper_margin A B M] with β hb he l
  apply (hard (δ:=top β) μ l (zero_le_one.trans hb) (h β hb l)).2.trans
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)))
    (Rect.positive μ β _).le

end Orbit
