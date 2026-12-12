import CoreGauss

/-! Exact central value for the Gaussian after integrating the spatial commutator. -/

noncomputable section
namespace StressGap
open Filter MeasureTheory

theorem kernel_integral (μ : ℝ) {N : ℕ} (hN : 0 < N) :
    (∫ s : ℝ, kernel μ N s) =
      (Real.sqrt (2 * Real.pi * N) : ℂ) * Real.exp ((N:ℝ) * (-(μ^2)/2)) := by
  let b : ℂ := (((2 * (N:ℝ))⁻¹ : ℝ) : ℂ)
  have hb : 0 < b.re := by
    simp only [b, Complex.ofReal_re]
    positivity
  have hb' : b = (2 * N : ℂ)⁻¹ := by simp [b]
  have hid (s : ℝ) :
      kernel μ N s = Complex.exp (Complex.I * (-(μ:ℂ)) * s) *
        Complex.exp (-b * (s:ℂ)^2) := by
    rw [kernel, ← Complex.exp_add, hb', div_eq_mul_inv]
    congr 1
    ring
  simp_rw [hid]
  rw [fourierIntegral_gaussian hb (-(μ:ℂ)), Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_exp, hb']
  congr 2
  · push_cast
    rw [div_inv_eq_mul]
    ring
  · push_cast
    ring
  · push_cast
    field_simp
    ring

theorem gauss_center {F : Slice} {c : ℂ} (h : ∀ s, F s 0 = c) (μ : ℝ)
    {N : ℕ} (hN : 0 < N) :
    gauss F μ N 0 =
      c * ((Real.sqrt (2 * Real.pi * N) : ℂ) * Real.exp ((N:ℝ) * (-(μ^2)/2))) := by
  simp_rw [gauss, h, integral_const_mul, kernel_integral μ hN]

theorem center_lower {F : Slice} {c : ℂ} (hc : c ≠ 0) (h : ∀ s, F s 0 = c)
    (μ : ℝ) : ∀ᶠ N : ℕ in Filter.atTop,
    Real.exp ((N:ℝ) * (-(μ^2)/2)) ≤ ‖gauss F μ N 0‖ := by
  have ht : Tendsto (fun N : ℕ => ‖c‖ * Real.sqrt (2 * Real.pi * N)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < 2 * Real.pi by positivity))
      ).const_mul_atTop (norm_pos_iff.mpr hc)
  filter_upwards [eventually_gt_atTop (0:ℕ), ht.eventually (eventually_ge_atTop 1)] with N hN hl
  rw [gauss_center h μ hN, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le,
    ← mul_assoc]
  exact le_mul_of_one_le_left (Real.exp_pos _).le hl

end StressGap
