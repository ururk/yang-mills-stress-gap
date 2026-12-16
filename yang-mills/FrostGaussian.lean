import Mathlib

/-! Compare the integral of a broad Gaussian on an embedded set with
the largest translated integral of a narrower Gaussian. The ambient
Gaussian integrals depend only on the fixed Euclidean space. -/
noncomputable section
namespace Frost
open MeasureTheory

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem gaussian_int {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : E => Real.exp (-t * ‖y‖^2)) := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b:=(t:ℂ)) (by simpa) 0 (0:E)
  simpa [Complex.norm_exp, ← Complex.ofReal_pow] using hi.norm

private theorem gaussian_pos {t : ℝ} (ht : 0 < t) :
    0 < ∫ y : E, Real.exp (-t * ‖y‖^2) :=
  integral_pos_of_integrable_nonneg_nonzero (by fun_prop) (gaussian_int ht)
    (fun _ => (Real.exp_pos _).le) (x:=(0:E)) (Real.exp_pos _).ne'

end

section
variable {E : Type} [NormedAddCommGroup E]

private theorem gaussian_lower (x y : E) :
    Real.exp (-2 * ‖x‖^2) * Real.exp (-386 * ‖y - x‖^2) ≤
      Real.exp (-1 * ‖y‖^2) * Real.exp (-384 * ‖y - x‖^2) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by simpa using norm_add_le (y-x) x
  nlinarith only [pow_le_pow_left₀ (norm_nonneg y) h 2, sq_nonneg (‖y-x‖ - ‖x‖)]

private theorem gaussian_upper (x y : E) :
    ‖Real.exp (-1 * ‖y‖^2) * Real.exp (-384 * ‖y - x‖^2)‖ ≤
      Real.exp (-1 * ‖y‖^2) := by
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))

end

theorem gaussian_bound (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (f : X → E), Continuous f → ∀ A : ℝ, 0 ≤ A →
        (∀ y : E, (∫ u, Real.exp (-384 * ‖y - f u‖^2) ∂μ) ≤ A) →
        (∫ u, Real.exp (-2 * ‖f u‖^2) ∂μ) ≤ C * A := by
  let B := ∫ y : E, Real.exp (-1 * ‖y‖^2)
  let b := ∫ y : E, Real.exp (-386 * ‖y‖^2)
  have hb : 0 < b := gaussian_pos (by norm_num)
  refine ⟨max 1 (B/b),le_max_left _ _,?_⟩
  intro X _ _ _ _ μ _ f hf A ha h
  let J (u : X) (y : E) := Real.exp (-1 * ‖y‖^2) * Real.exp (-384 * ‖y - f u‖^2)
  have hB : Integrable (fun y : E => Real.exp (-1 * ‖y‖^2)) := gaussian_int (by norm_num)
  have hi : Integrable (Function.uncurry J) (μ.prod volume) := by
    apply (hB.comp_snd μ).mono'
    · exact (show Continuous (Function.uncurry J) by unfold Function.uncurry J; fun_prop).aestronglyMeasurable
    exact ae_of_all _ fun p => gaussian_upper (f p.1) p.2
  have hi' (u : X) : Integrable (J u) := by
    apply hB.mono'
    · exact (show Continuous (J u) by unfold J; fun_prop).aestronglyMeasurable
    exact ae_of_all _ fun y => gaussian_upper (f u) y
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  calc
    _ = ∫ u, Real.exp (-2 * ‖f u‖^2) * b ∂μ := by rw [integral_mul_const]
    _ ≤ ∫ u, (∫ y, J u y) ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg
        (Real.exp_pos _).le hb.le) hi.integral_prod_left (ae_of_all _ fun u => ?_)
      change Real.exp (-2 * ‖f u‖^2) * b ≤ ∫ y, J u y
      unfold b
      rw [← integral_sub_right_eq_self (fun y : E => Real.exp (-386 * ‖y‖^2)) (f u),
        ← integral_const_mul]
      exact integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg
        (Real.exp_pos _).le (Real.exp_pos _).le) (hi' u) (ae_of_all _ (gaussian_lower (f u)))
    _ = ∫ y, ∫ u, J u y ∂μ := integral_integral_swap hi
    _ ≤ ∫ y : E, Real.exp (-1 * ‖y‖^2) * A := by
      refine integral_mono hi.integral_prod_right (hB.mul_const A) ?_
      intro y
      change (∫ u, Real.exp (-1 * ‖y‖^2) * Real.exp (-384 * ‖y - f u‖^2) ∂μ) ≤ _
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h y) (Real.exp_pos _).le
    _ = B * A := integral_mul_const _ _

end Frost
