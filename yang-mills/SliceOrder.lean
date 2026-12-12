import Frequency

/-! # Uniform distributional order from polynomial growth

Use continuity of the angular Fourier transform on the Schwartz space and
control one output seminorm by a finite family of input seminorms.  Taking
two extra powers gives an integrable majorant, uniform in spatial frequency.
-/

noncomputable section
namespace StressGap
open MeasureTheory
open scoped SchwartzMap FourierTransform

def asSchwartz {f : ℝ → ℝ} (hf : Rapid f) : 𝓢(ℝ, ℝ) :=
  ⟨f, hf.1, by
    intro k n
    obtain ⟨c, hc⟩ := hf.2 k n
    refine ⟨c, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hc x⟩

/-- Mathlib's transform uses cycles per unit time. The pairing uses radians. -/
def angular : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearEquiv.smulOfNeZero ℝ ℝ ((2 * Real.pi)⁻¹) (by positivity)).toContinuousLinearEquiv ∘L
    SchwartzMap.fourierTransformCLM ℝ ∘L SchwartzMap.postcompCLM Complex.ofRealCLM

lemma angular_apply {f : ℝ → ℝ} (hf : Rapid f) (s : ℝ) :
    angular (asSchwartz hf) s =
      ∫ x : ℝ, Complex.exp (-Complex.I * (s : ℂ) * x) * (f x : ℂ) := by
  change 𝓕 (fun x : ℝ => (f x : ℂ)) ((2 * Real.pi)⁻¹ * s) = _
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  have h : -2 * Real.pi * x * ((2 * Real.pi)⁻¹ * s) = -(s * x) := by field_simp
  rw [h, Complex.ofReal_neg, Complex.ofReal_mul, smul_eq_mul]
  ring_nf

/-- The input cutoff and constant are allowed to depend on the output weight. -/
private lemma angular_weight (n : ℕ) :
    ∃ (r : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ (f : ℝ → ℝ) (_ : Rapid f) (B : ℝ), 0 ≤ B →
      jetBound f r B → ∀ s : ℝ,
        (1 + |s|)^n * ‖∫ x : ℝ, Complex.exp (-Complex.I * (s : ℂ) * x) * (f x : ℂ)‖ ≤ A * B := by
  let q := (Finset.Iic (n, (0 : ℕ))).sup (schwartzSeminormFamily ℝ ℝ ℂ)
  have hq : Continuous q := Seminorm.continuous_finsetSup
    (fun i _ => (schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm i)
  obtain ⟨S, c, _, hbound⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ ℝ ℝ)
    (q.comp angular.toLinearMap) (hq.comp angular.continuous)
  let r := S.sup (fun i => max i.1 i.2)
  refine ⟨r, 2 ^ n * c, by positivity, ?_⟩
  intro f hf B hB hj s
  have hS : S.sup (schwartzSeminormFamily ℝ ℝ ℝ) (asSchwartz hf) ≤ B := by
    apply Seminorm.finset_sup_apply_le hB
    intro i hi
    have hi' : max i.1 i.2 ≤ r := Finset.le_sup (f := fun i => max i.1 i.2) hi
    apply SchwartzMap.seminorm_le_bound' ℝ i.1 i.2 (asSchwartz hf) hB
    intro x
    rw [Real.norm_eq_abs]
    exact hj i.1 (max_le_iff.mp hi').1 i.2 (max_le_iff.mp hi').2 x
  have hq' : q (angular (asSchwartz hf)) ≤ c * B := by
    apply (Seminorm.le_def.mp hbound (asSchwartz hf)).trans
    exact mul_le_mul_of_nonneg_left hS c.coe_nonneg
  have hw := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, 0))
    (k := n) (n := 0) le_rfl le_rfl (angular (asSchwartz hf)) s
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, angular_apply] at hw
  rw [mul_assoc]
  exact hw.trans (mul_le_mul_of_nonneg_left hq' (by positivity))

private lemma integrable_weight :
    Integrable (fun s : ℝ => ((1 + |s|) ^ 2)⁻¹) := by
  have h := integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 2) (by norm_num)
  convert h using 1
  funext s
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two]

theorem polynomial_order {F : Slice} {μ : ℝ} {C : ℝ} {d : ℕ} (hc : 0 ≤ C)
    (h : ∀ (s p : ℝ), |p| ≤ μ → ‖F s (p : ℂ)‖ ≤ C * (1 + |s|)^d) :
    UniformOrder F μ := by
  obtain ⟨r, A, hA, hw⟩ := angular_weight (d + 2)
  let w (s : ℝ) := ((1 + |s|) ^ 2)⁻¹
  have hwi : Integrable w := integrable_weight
  have hw0 : 0 ≤ ∫ s : ℝ, w s := integral_nonneg (fun s => by unfold w; positivity)
  refine ⟨r, C * A * (∫ s : ℝ, w s), by positivity, ?_⟩
  intro p hp f hf B hB hj
  unfold pairing
  calc
    _ ≤ ∫ s : ℝ, (C * A * B) * w s := by
      apply norm_integral_le_of_norm_le (hwi.const_mul _)
      filter_upwards with s
      have he : ‖Complex.exp (-Complex.I * (μ : ℂ) * s)‖ = 1 := by
        simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
      rw [norm_mul, norm_mul, he, mul_one]
      apply (mul_le_mul_of_nonneg_right (h s p hp) (norm_nonneg _)).trans
      unfold w
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hw' := mul_le_mul_of_nonneg_left (hw f hf B hB hj s) hc
      rw [pow_add] at hw'
      convert hw' using 1 <;> ring
    _ = _ := by rw [integral_const_mul]; ring

end StressGap
