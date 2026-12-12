import OrbitCutoff

/-! Hard truncation at fixed energy per site. A lower bound on the
normalizer controls both the relative tail and the logarithmic error. -/
noncomputable section
namespace Orbit
open MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image)

def restrictZ (l : Rect.Size) (β δ : ℝ) :=
  ∫ U : Rect.Configuration g l in {U | Rect.wilsonEnergy U ≤ δ * Fintype.card (Rect.Site l)},
    Real.exp (-β * Rect.wilsonEnergy U) ∂(Rect.prior g l μ)

variable [IsProbabilityMeasure μ] (l : Rect.Size) {β δ A : ℝ}

theorem hard (hb : 0 ≤ β)
    (hp : -A * Fintype.card (Rect.Site l) ≤ Real.log (Rect.normalizer μ l β)) :
    0 ≤ Rect.normalizer μ l β - restrictZ μ l β δ ∧
    Rect.normalizer μ l β - restrictZ μ l β δ ≤
      Real.exp ((A-β*δ) * Fintype.card (Rect.Site l)) * Rect.normalizer μ l β := by
  let V := (Fintype.card (Rect.Site l) : ℝ)
  let ν := Rect.prior g l μ
  let S := {U : Rect.Configuration g l | Rect.wilsonEnergy U ≤ δ * V}
  let W (U : Rect.Configuration g l) := Real.exp (-β * Rect.wilsonEnergy U)
  have hm : MeasurableSet S :=
    measurableSet_le (Rect.continuous_energy g l).measurable measurable_const
  have hi : Integrable W ν :=
    (continuous_const.mul (Rect.continuous_energy g l)).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : Rect.normalizer μ l β - restrictZ μ l β δ = ∫ U in Sᶜ, W U ∂ν :=
    (setIntegral_compl hm hi).symm
  rw [he]
  refine ⟨integral_nonneg fun _ => (Real.exp_pos _).le, ?_⟩
  calc
    _ ≤ ∫ _ in Sᶜ, Real.exp (-β * (δ*V)) ∂ν := by
      apply setIntegral_mono_on hi.integrableOn integrableOn_const hm.compl
      intro U hU
      have hu : δ * V < Rect.wilsonEnergy U := lt_of_not_ge hU
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu.le (neg_nonpos.mpr hb))
    _ ≤ ∫ _ : Rect.Configuration g l, Real.exp (-β * (δ*V)) ∂ν :=
      setIntegral_le_integral (integrable_const _) (ae_of_all _ fun _ => (Real.exp_pos _).le)
    _ = Real.exp ((A-β*δ) * V) * Real.exp (-A * V) := by
      rw [integral_const, probReal_univ, one_smul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Real.le_log_iff_exp_le (Rect.positive μ β l)).mp hp) (Real.exp_pos _).le

theorem hard_log (hb : 0 ≤ β)
    (hp : -A * Fintype.card (Rect.Site l) ≤ Real.log (Rect.normalizer μ l β))
    (hr : Real.exp ((A-β*δ) * Fintype.card (Rect.Site l)) ≤ 1/2) :
    0 < restrictZ μ l β δ ∧
    0 ≤ Real.log (Rect.normalizer μ l β) - Real.log (restrictZ μ l β δ) ∧
    Real.log (Rect.normalizer μ l β) - Real.log (restrictZ μ l β δ) ≤
      2 * Real.exp ((A-β*δ) * Fintype.card (Rect.Site l)) := by
  obtain ⟨hn,hu⟩ := hard μ l (δ:=δ) hb hp
  have hz := Rect.positive μ β l
  have he : Rect.normalizer μ l β ≤ 2 * restrictZ μ l β δ := by
    linarith only [hu,mul_le_mul_of_nonneg_right hr hz.le]
  have hp' : 0 < restrictZ μ l β δ := by linarith only [hz,he]
  refine ⟨hp',sub_nonneg.mpr (Real.log_le_log hp' (sub_nonneg.mp hn)),?_⟩
  rw [← Real.log_div hz.ne' hp'.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hz hp')).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hp']
  linarith only [hu, mul_le_mul_of_nonneg_left he
    (Real.exp_pos ((A-β*δ) * Fintype.card (Rect.Site l))).le]

end Orbit
