import JointSupport
import CommCausal

/-! # A spacetime kernel for joint frequency tests

The tests use angular frequencies.  The factor of 2π in Mathlib's convention
is removed by a dilation in each transform, and restored in Fourier inversion.
-/
noncomputable section
namespace StressGap
open MeasureTheory Set YangMills
open scoped ContDiff SchwartzMap FourierTransform RealInnerProductSpace

section Angular

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

private def radians (f : 𝓢(V, ℝ)) : 𝓢(V, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearEquiv.smulOfNeZero ℝ V ((2 * Real.pi)⁻¹) (by positivity)).toContinuousLinearEquiv
    (𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM f))

private lemma radians_apply (f : 𝓢(V, ℝ)) (x : V) :
    radians f x = ∫ k : V, Complex.exp (-Complex.I * (⟪k, x⟫ : ℝ)) * (f k : ℂ) := by
  change 𝓕 (fun k : V => (f k : ℂ)) ((2 * Real.pi)⁻¹ • x) = _
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with k
  rw [real_inner_smul_right, show -2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪k, x⟫) =
    -⟪k, x⟫ by field_simp, Complex.ofReal_neg, smul_eq_mul]
  ring_nf

private lemma radians_zero (f : 𝓢(V, ℝ)) (p : V) (hp : f p = 0) :
    (∫ x : V, radians f x * Complex.exp ((⟪p, x⟫ : ℝ) * Complex.I)) = 0 := by
  let F := SchwartzMap.postcompCLM Complex.ofRealCLM f
  let G := fun y : V => Complex.exp (↑(2 * Real.pi * ⟪y,p⟫) * Complex.I) • 𝓕 (F : V → ℂ) y
  have hi : (∫ y, G y) = 0 := by
    unfold G
    rw [← Real.fourierInv_eq', F.continuous.fourierInv_fourier_eq F.integrable (𝓕 F).integrable]
    simp [F, hp]
  have hz := Measure.integral_comp_inv_smul (volume : Measure V) G (2 * Real.pi)
  rw [hi, smul_zero] at hz
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards with x
  unfold G
  rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (by positivity),
    one_mul, real_inner_comm, smul_eq_mul, mul_comm]
  rfl

private lemma schwartz_weight (f : 𝓢(V, ℂ)) (d : ℕ) :
    Integrable (fun x : V => (1 + ‖x‖)^d * ‖f x‖) := by
  suffices ∀ j : ℕ, Integrable (fun x : V => ‖x‖^j * (1 + ‖x‖)^d * ‖f x‖) by
    simpa using this 0
  induction d with
  | zero =>
    intro j
    simpa only [pow_zero, mul_one] using f.integrable_pow_mul volume j
  | succ d ih =>
    intro j
    apply ((ih j).add (ih (j+1))).congr
    filter_upwards with x
    simp only [Pi.add_apply, pow_succ]
    ring

end Angular

variable (μ : ℝ) (f : 𝓢(ℝ, ℝ))

private def timeFactor (s : ℝ) := Complex.exp (-Complex.I * (μ : ℂ) * s) * angular f s

/-- Spacetime test corresponding to the product of the temporal test at ω−μ
and the spatial test at k. -/
def kernelTest (g : Space → ℝ) (y : ℝ × Space) : ℂ :=
  timeFactor μ f y.1 * ∫ k : Space, Complex.exp (-Complex.I * (⟪k, y.2⟫ : ℝ)) * (g k : ℂ)

private lemma timeFactor_continuous : Continuous (timeFactor μ f) := by
  unfold timeFactor
  fun_prop

private lemma timeFactor_norm (s : ℝ) : ‖timeFactor μ f s‖ = ‖angular f s‖ := by
  simp [timeFactor, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma timeFactor_weight (d : ℕ) :
    Integrable (fun s : ℝ => (1 + |s|)^d * ‖timeFactor μ f s‖) := by
  simpa only [timeFactor_norm, Real.norm_eq_abs] using schwartz_weight (angular f) d

variable {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
include hg hc

private lemma kernel_form (y : ℝ × Space) :
    kernelTest μ f g y = timeFactor μ f y.1 * radians (hc.toSchwartzMap hg) y.2 := by
  rw [radians_apply]
  rfl

theorem kernel_continuous : Continuous (kernelTest μ f g) := by
  simp_rw [show kernelTest μ f g = fun y =>
    timeFactor μ f y.1 * radians (hc.toSchwartzMap hg) y.2 from funext (kernel_form μ f hg hc)]
  exact ((timeFactor_continuous μ f).comp continuous_fst).mul
    ((radians (hc.toSchwartzMap hg)).continuous.comp continuous_snd)

theorem kernel_weight (d : ℕ) :
    Integrable (fun y : ℝ × Space => (1 + |y.1| + ‖y.2‖)^d * ‖kernelTest μ f g y‖) := by
  have h := kernel_continuous μ f hg hc
  apply ((timeFactor_weight μ f d).mul_prod
    (schwartz_weight (radians (hc.toSchwartzMap hg)) d)).mono'
  · apply Continuous.aestronglyMeasurable
    fun_prop
  filter_upwards with y
  rw [Real.norm_of_nonneg (by positivity), kernel_form μ f hg hc, norm_mul,
    mul_mul_mul_comm ((1 + |y.1|)^d), ← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg (abs_nonneg y.1) (norm_nonneg y.2)]

theorem kernel_integrable : Integrable (kernelTest μ f g) := by
  apply (kernel_weight μ f hg hc 0).mono' (kernel_continuous μ f hg hc).aestronglyMeasurable
  exact ae_of_all _ fun y => by simp

omit hg hc in
theorem inner_join (p : Spacetime) (y : ℝ × Space) :
    ⟪p, join y⟫ = YangMills.time p * y.1 + ⟪spatial p, y.2⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp only [join, spatial, YangMills.time, timeAxis, WithLp.ofLp_toLp, Fin.snoc_last,
    Fin.snoc_castSucc, Real.inner_apply]
  ring

theorem kernel_zero (p : Spacetime)
    (hp : f (YangMills.time p - μ) = 0 ∨ g (spatial p) = 0) :
    (∫ y : ℝ × Space, kernelTest μ f g y *
      Complex.exp (↑(inner ℝ p (join y)) * Complex.I)) = 0 := by
  let F (s : ℝ) := radians f s *
    Complex.exp (↑(inner ℝ (YangMills.time p - μ) s) * Complex.I)
  let G (x : Space) := radians (hc.toSchwartzMap hg) x *
    Complex.exp (↑(inner ℝ (spatial p) x) * Complex.I)
  calc
    _ = ∫ y : ℝ × Space, F y.1 * G y.2 := by
      apply integral_congr_ae
      filter_upwards with y
      rw [kernel_form μ f hg hc, inner_join, timeFactor]
      unfold F G
      have hphase : (↑(YangMills.time p * y.1 + ⟪spatial p, y.2⟫) : ℂ) * Complex.I =
          ↑(inner ℝ (YangMills.time p - μ) y.1) * Complex.I +
          ↑(⟪spatial p, y.2⟫ : ℝ) * Complex.I - (-Complex.I * (μ : ℂ) * y.1) := by
        simp only [Real.inner_apply, Complex.ofReal_add, Complex.ofReal_sub,
          Complex.ofReal_mul]
        ring
      rw [hphase, Complex.exp_sub, Complex.exp_add, show angular f = radians f from rfl]
      field_simp
    _ = (∫ s, F s) * ∫ x, G x := integral_prod_mul F G
    _ = 0 := by
      rcases hp with hp | hp
      · rw [show (∫ s, F s) = 0 from radians_zero f _ hp, zero_mul]
      · rw [show (∫ x, G x) = 0 from radians_zero (hc.toSchwartzMap hg) _ hp, mul_zero]

variable {K : ℝ × Space → ℂ}

omit hg hc in
private lemma amplitude_integrable (h : LightCone K) :
    Integrable (fun y : ℝ × Space => timeFactor μ f y.1 * K y) := by
  have ha := timeFactor_continuous μ f
  have hK := h.continuous
  obtain ⟨C, d, _, hC⟩ := h.spatial_abs_polynomial
  rw [Measure.volume_eq_prod]
  apply (integrable_prod_iff ((ha.comp continuous_fst).mul hK).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun s => (h.integrable s).const_mul (timeFactor μ f s)), ?_⟩
  apply ((timeFactor_weight μ f d).const_mul C).mono'
  · exact ((ha.comp continuous_fst).mul hK).norm.stronglyMeasurable.integral_prod_right'
      |>.aestronglyMeasurable
  filter_upwards with s
  change ‖∫ x : Space, ‖timeFactor μ f s * K (s,x)‖‖ ≤ C * ((1 + |s|)^d * ‖timeFactor μ f s‖)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [norm_mul, integral_const_mul]
  rw [← mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC s) (norm_nonneg _)

/-- The order of integration in JointSupport agrees with spacetime testing.
Absolute convergence uses compact support in space at each time, the common
polynomial bound on spatial integrals, and rapid decay of the temporal test. -/
theorem kernel_identity (h : LightCone K) :
    (∫ y : ℝ × Space, kernelTest μ f g y * K y) =
      ∫ k : Space, g k • temporalTest K μ f k := by
  let A (y : ℝ × Space) := timeFactor μ f y.1 * K y
  let J (y : ℝ × Space) (k : Space) :=
    A y * (Complex.exp (-Complex.I * (⟪k, y.2⟫ : ℝ)) * (g k : ℂ))
  have hA : Integrable A := amplitude_integrable μ f h
  have ha : Continuous A := ((timeFactor_continuous μ f).comp continuous_fst).mul h.continuous
  have hgc := hg.continuous
  have hJ : Continuous (Function.uncurry J) := by
    unfold Function.uncurry J
    fun_prop
  have hnorm (y : ℝ × Space) (k : Space) : ‖J y k‖ = ‖A y‖ * ‖g k‖ := by
    simp [J, Complex.norm_exp, Complex.mul_re, Real.norm_eq_abs]
  have hi : Integrable (Function.uncurry J)
      ((volume : Measure (ℝ × Space)).prod (volume : Measure Space)) := by
    apply (hA.norm.mul_prod (hgc.integrable_of_hasCompactSupport hc).norm).mono'
      hJ.aestronglyMeasurable
    exact ae_of_all _ (fun y => (hnorm y.1 y.2).le)
  have hi' (k : Space) : Integrable (fun y => J y k) := by
    apply (hA.norm.mul_const ‖g k‖).mono'
      (hJ.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    exact ae_of_all _ (fun y => (hnorm y k).le)
  calc
    _ = ∫ y : ℝ × Space, ∫ k : Space, J y k := by
      apply integral_congr_ae
      filter_upwards with y
      unfold J A kernelTest
      rw [integral_const_mul]
      ring
    _ = ∫ k : Space, ∫ y : ℝ × Space, J y k := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with k
      rw [Measure.volume_eq_prod, integral_prod _ (hi' k)]
      change _ = g k • (∫ s : ℝ, spatialMomentum K s k *
        Complex.exp (-Complex.I * (μ : ℂ) * s) * angular f s)
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with s
      rw [spatialMomentum, ← integral_mul_const, ← integral_mul_const, ← integral_smul]
      apply integral_congr_ae
      filter_upwards with x
      unfold J A timeFactor
      rw [← Complex.coe_smul, smul_eq_mul]
      ring

end StressGap
