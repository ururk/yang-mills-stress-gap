import OrbitMean
import OrbitBall

/-! A continuous cutoff in the Wilson energy per site loses at most
the mean density divided by the cutoff scale. -/
noncomputable section
namespace Orbit
open MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

def cut (δ : ℝ) (U : Rect.Configuration g l) : ℝ :=
  max 0 (1 - (Rect.wilsonEnergy U / (Fintype.card (Rect.Site l):ℝ)) / δ)

def expect (μ : Measure g.image) (β : ℝ) (F : Rect.Configuration g l → ℝ) :=
  (∫ U, Real.exp (-β * Rect.wilsonEnergy U) * F U ∂(Rect.prior g l μ)) /
    Rect.normalizer μ l β

theorem cut_cont (g : GaugeGroup) (l : Rect.Size) (δ : ℝ) :
    Continuous (cut (g:=g) (l:=l) δ) :=
  continuous_const.max (continuous_const.sub
    (((Rect.continuous_energy g l).div_const _).div_const _))

theorem wilson_nonneg (U : Rect.Configuration g l) : 0 ≤ Rect.wilsonEnergy U := by
  unfold Rect.wilsonEnergy
  exact Finset.sum_nonneg fun p _ =>
    Mirror.w_nonneg (Rect.plaquette U p.1 p.2.val.1 p.2.val.2)

theorem cut_bounds {δ : ℝ} (hδ : 0 < δ) (U : Rect.Configuration g l) :
    0 ≤ cut δ U ∧ cut δ U ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one
    (sub_le_self _ (div_nonneg (div_nonneg (wilson_nonneg U) (Nat.cast_nonneg _)) hδ.le))⟩

theorem cut_estimate (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {F : Rect.Configuration g l → ℝ}
    (hc : Continuous F) (hb : ∀ U, 0 ≤ F U ∧ F U ≤ 1) :
    expect μ β F - density μ l β / δ ≤ expect μ β (fun U => cut δ U * F U) ∧
      expect μ β (fun U => cut δ U * F U) ≤ expect μ β F := by
  let ν := Rect.prior g l μ
  let W (U : Rect.Configuration g l) := Real.exp (-β * Rect.wilsonEnergy U)
  let n := (Fintype.card (Rect.Site l):ℝ)
  have hw : Continuous W := (continuous_const.mul (Rect.continuous_energy g l)).rexp
  have hf : Integrable (fun U => W U * F U) ν :=
    (hw.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun U => W U * (cut δ U * F U)) ν :=
    (hw.mul ((cut_cont g l δ).mul hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : Integrable (fun U => W U * Rect.wilsonEnergy U) ν :=
    (hw.mul (Rect.continuous_energy g l)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz := (Rect.positive μ β l).le
  constructor
  · have hl (U : Rect.Configuration g l) :
        W U * F U - W U * Rect.wilsonEnergy U / n / δ ≤ W U * (cut δ U * F U) := by
      have hn : 0 ≤ Rect.wilsonEnergy U / n / δ :=
        div_nonneg (div_nonneg (wilson_nonneg U) (Nat.cast_nonneg _)) hδ.le
      rw [mul_div_assoc, mul_div_assoc, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (hb U).1)
      linarith only [mul_le_of_le_one_right hn (hb U).2]
    have hi := integral_mono (hf.sub' ((he.div_const n).div_const δ)) hg hl
    rw [integral_sub hf ((he.div_const n).div_const δ), integral_div, integral_div] at hi
    convert! div_le_div_of_nonneg_right hi hz using 1
    unfold expect density W ν n
    ring
  · refine div_le_div_of_nonneg_right (integral_mono hg hf fun U => ?_) hz
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hb U).1 (cut_bounds hδ U).2)
      (Real.exp_pos _).le

end Orbit
