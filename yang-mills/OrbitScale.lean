import OrbitRunning

/-! At inverse square root cutoff the discarded contribution of every
bounded observable vanishes uniformly once the pressure has log growth. -/
noncomputable section
namespace Orbit
open MeasureTheory Filter YangMills YangMills.Wilson
open scoped Topology WilsonCut

def width (β : ℝ) := (Real.sqrt β)⁻¹

theorem width_pos {β : ℝ} (hb : 0 < β) : 0 < width β :=
  inv_pos.mpr (Real.sqrt_pos.mpr hb)

theorem width_zero : Tendsto width atTop (𝓝 0) :=
  Real.tendsto_sqrt_atTop.inv_tendsto_atTop

theorem over_sqrt (A B : ℝ) :
    Tendsto (fun β : ℝ => (A+B*Real.log β) / Real.sqrt β) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => A / Real.sqrt β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun β : ℝ => Real.log β / Real.sqrt β) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  simpa only [add_div,mul_div_assoc,mul_zero,add_zero] using h1.add (h2.const_mul B)

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]

theorem density_rate {A B β : ℝ} (hb : 0 < β) (l : Rect.Size)
    (hl : -(A+B*Real.log β)*Fintype.card (Rect.Site l) ≤ Real.log (Rect.normalizer μ l β)) :
    density μ l β ≤ (A+B*Real.log β)/β ∧
      density μ l β / width β ≤ (A+B*Real.log β)/Real.sqrt β := by
  have hv : 0 < (Fintype.card (Rect.Site l) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α:=Rect.Site l))
  have hu : density μ l β ≤ (A+B*Real.log β)/β := by
    rw [le_div_iff₀ hb, mul_comm]
    apply (mean_le μ l β).trans
    rw [div_le_iff₀ hv]
    linarith only [hl]
  refine ⟨hu,(div_le_div_of_nonneg_right hu (width_pos hb).le).trans_eq ?_⟩
  have hs := Real.sqrt_pos.mpr hb
  unfold width
  rw [div_inv_eq_mul,div_mul_eq_mul_div,div_eq_div_iff hb.ne' hs.ne']
  rw [mul_assoc, ← sq, Real.sq_sqrt hb.le]

theorem small_discard
    (hr : ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ β : ℝ, 1 ≤ β → ∀ l : Rect.Size,
      -(A+B*Real.log β)*Fintype.card (Rect.Site l) ≤ Real.log (Rect.normalizer μ l β))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, 0 < β ∧ ∀ l : Rect.Size, density μ l β / width β < ε := by
  obtain ⟨A,B,_,_,h⟩ := hr
  filter_upwards [eventually_ge_atTop (1:ℝ),(over_sqrt A B).eventually (gt_mem_nhds he)]
    with β hb hu
  have hβ : 0 < β := zero_lt_one.trans_le hb
  exact ⟨hβ,fun l => (density_rate μ hβ l (h β hb l)).2.trans_lt hu⟩

end Orbit
