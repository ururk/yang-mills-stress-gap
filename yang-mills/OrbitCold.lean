import OrbitHard

/-! Comparison with a larger inverse coupling bounds the contribution
of low energies. Subtracting two cutoffs isolates a half-open shell. -/
noncomputable section
namespace Orbit
open MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] (l : Rect.Size)

theorem cold {β δ K M : ℝ} (hb : 0 ≤ β) (hk : 1 ≤ K)
    (hp : M * Fintype.card (Rect.Site l) ≤ Real.log (Rect.normalizer μ l β) -
      Real.log (Rect.normalizer μ l (K*β))) :
    restrictZ μ l β δ ≤ Real.exp (((K-1)*β*δ - M)*Fintype.card (Rect.Site l)) *
      Rect.normalizer μ l β := by
  let V := (Fintype.card (Rect.Site l) : ℝ)
  let ν := Rect.prior g l μ
  let S := {U : Rect.Configuration g l | Rect.wilsonEnergy U ≤ δ * V}
  let W (b : ℝ) (U : Rect.Configuration g l) := Real.exp (-b * Rect.wilsonEnergy U)
  let c := Real.exp ((K-1)*β*δ*V)
  have hc : 0 < c := Real.exp_pos _
  have hm : MeasurableSet S :=
    measurableSet_le (Rect.continuous_energy g l).measurable measurable_const
  have hi (b : ℝ) : Integrable (W b) ν :=
    (continuous_const.mul (Rect.continuous_energy g l)).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ U in S, c * W (K*β) U ∂ν := by
      apply setIntegral_mono_on (hi β).integrableOn ((hi (K*β)).const_mul c).integrableOn hm
      intro U hU
      have ht : Rect.wilsonEnergy U ≤ δ * V := hU
      unfold W c
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg (sub_nonneg.mpr hk) hb)]
    _ ≤ c * Rect.normalizer μ l (K*β) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral (hi _) (ae_of_all _ fun _ => (Real.exp_pos _).le)) hc.le
    _ ≤ _ := by
      have hx := Rect.positive μ β l
      have hy := Rect.positive μ (K*β) l
      apply (Real.log_le_log_iff (mul_pos hc hy) (mul_pos (Real.exp_pos _) hx)).mp
      rw [Real.log_mul hc.ne' hy.ne', Real.log_mul (Real.exp_pos _).ne' hx.ne']
      unfold c V
      rw [Real.log_exp, Real.log_exp]
      linarith only [hp]

theorem shell_eq (β : ℝ) {a b : ℝ} (hab : a ≤ b) :
    restrictZ μ l β b - restrictZ μ l β a =
      ∫ U : Rect.Configuration g l in {U | a*Fintype.card (Rect.Site l) < Rect.wilsonEnergy U ∧
        Rect.wilsonEnergy U ≤ b*Fintype.card (Rect.Site l)},
        Real.exp (-β*Rect.wilsonEnergy U) ∂(Rect.prior g l μ) := by
  let S (d : ℝ) := {U : Rect.Configuration g l |
    Rect.wilsonEnergy U ≤ d * Fintype.card (Rect.Site l)}
  have hm : MeasurableSet (S a) :=
    measurableSet_le (Rect.continuous_energy g l).measurable measurable_const
  have hs : S a ⊆ S b := fun _ h => le_trans h (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))
  have hi : Integrable (fun U => Real.exp (-β * Rect.wilsonEnergy U)) (Rect.prior g l μ) :=
    (continuous_const.mul (Rect.continuous_energy g l)).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (setIntegral_sdiff hm hi.integrableOn hs).symm.trans ?_
  apply setIntegral_congr_set
  refine ae_of_all _ fun U => ?_
  change (Rect.wilsonEnergy U ≤ b * Fintype.card (Rect.Site l) ∧
    ¬ Rect.wilsonEnergy U ≤ a * Fintype.card (Rect.Site l)) =
    (a * Fintype.card (Rect.Site l) < Rect.wilsonEnergy U ∧
      Rect.wilsonEnergy U ≤ b * Fintype.card (Rect.Site l))
  rw [not_le, and_comm]

end Orbit
