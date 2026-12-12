import Mathlib
import YangMills.Wightman

/-! # Spectral averaging from the W0 characteristic function

The diagonal law suffices. Test the averaged vector against every translate
of the original vector, then against the average itself.
-/

noncomputable section
namespace StressGap
open YangMills MeasureTheory

variable {H : HilbertSpace} {L : FieldLabels}

theorem orbit_integrable (A : WightmanTheory H L) (X : ℝ × Space → Spacetime)
    (hx : Continuous X) (φ : ℝ × Space → ℂ) (hi : Integrable φ) (v : H.carrier) :
    Integrable (fun y => φ y • A.translations.operator (X y) v) := by
  have hc := (A.translations.stronglyContinuous v).comp hx
  apply (hi.norm.mul_const ‖v‖).mono' (hi.aestronglyMeasurable.smul hc.aestronglyMeasurable)
  filter_upwards with y
  change ‖φ y • A.translations.operator (X y) v‖ ≤ ‖φ y‖ * ‖v‖
  rw [norm_smul, A.translations.unitary]

private lemma matrix_coeff (A : WightmanTheory H L) (h : A.W0)
    (v : H.carrier) (z x : Spacetime) :
    inner ℂ (A.translations.operator z v) (A.translations.operator x v) =
      charFun (A.energyMomentum.diagonal v) (x - z) := by
  have H := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (A.translations.operator z)).mp
    (A.translations.unitary z) v (A.translations.operator (x-z) v)
  have he : A.translations.operator z (A.translations.operator (x-z) v) =
      A.translations.operator x v := by
    rw [← ContinuousLinearMap.comp_apply, A.translations.add, add_sub_cancel]
  rw [he] at H
  rw [h.spectralRepresentation]
  exact H

private lemma test_charFun (ν : Measure Spacetime) [IsFiniteMeasure ν]
    (X : ℝ × Space → Spacetime) (hx : Continuous X) (φ : ℝ × Space → ℂ) (hi : Integrable φ)
    (hz : ∀ᵐ p ∂ν, (∫ y, φ y * Complex.exp (↑(inner ℝ p (X y)) * Complex.I)) = 0)
    (z : Spacetime) :
    (∫ y, φ y * charFun ν (X y - z)) = 0 := by
  let J (y : ℝ × Space) (p : Spacetime) :=
    φ y * Complex.exp (↑(inner ℝ p (X y - z)) * Complex.I)
  have hJ : Integrable (Function.uncurry J) (volume.prod ν) := by
    apply (hi.norm.mul_prod (integrable_const (μ := ν) (1 : ℝ))).mono'
    · have hc : Continuous (fun a : (ℝ × Space) × Spacetime =>
          Complex.exp (↑(inner ℝ a.2 (X a.1 - z)) * Complex.I)) := by fun_prop
      exact hi.aestronglyMeasurable.comp_fst.mul hc.aestronglyMeasurable
    filter_upwards with a
    simp [Function.uncurry, J, Complex.norm_exp]
  calc
    _ = ∫ y, ∫ p, J y p ∂ν := by simp only [J, integral_const_mul, charFun_apply]
    _ = ∫ p, (∫ y, J y p) ∂ν := integral_integral_swap hJ
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with p hp
      have he (y : ℝ × Space) :
          J y p = (φ y * Complex.exp (↑(inner ℝ p (X y)) * Complex.I)) *
            Complex.exp (-(↑(inner ℝ p z) * Complex.I)) := by
        unfold J
        rw [inner_sub_right, Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add, mul_assoc]
      simp_rw [he]
      rw [integral_mul_const, hp, zero_mul, Pi.zero_apply]

theorem spectral_zero (A : WightmanTheory H L) (h : A.W0) (X : ℝ × Space → Spacetime)
    (hx : Continuous X) (φ : ℝ × Space → ℂ) (hi : Integrable φ) (v : H.carrier)
    (hz : ∀ᵐ p ∂A.energyMomentum.diagonal v,
      (∫ y, φ y * Complex.exp (↑(inner ℝ p (X y)) * Complex.I)) = 0) :
    (∫ y, φ y • A.translations.operator (X y) v) = 0 := by
  let w := ∫ y, φ y • A.translations.operator (X y) v
  have ho := orbit_integrable A X hx φ hi v
  have hw (u : H.carrier) : inner ℂ u w = ∫ y, φ y * inner ℂ u (A.translations.operator (X y) v) := by
    simpa only [innerSL_apply_apply, inner_smul_right] using
      ((innerSL ℂ u).integral_comp_comm ho).symm
  have hzero (z : Spacetime) : inner ℂ w (A.translations.operator z v) = 0 := by
    rw [inner_eq_zero_symm, hw]
    simp_rw [matrix_coeff A h]
    exact test_charFun _ X hx φ hi hz z
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change inner ℂ w w = 0
  rw [hw]
  simp [hzero]

end StressGap
