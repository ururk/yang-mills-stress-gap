import Mathlib

/-! # Holomorphic comparison for the stress gap argument

The harmonic majorant of Section 5 of StressGap.md is the real part of
`barrier μ`.  Each side of the rectangle uses a different estimate on the
transformed Gaussian integral. -/

noncomputable section
namespace StressGap

def scale (μ : ℝ) : ℝ := μ / Real.cosh 10

def arg (μ : ℝ) (z : ℂ) : ℂ := (scale μ : ℂ) * Complex.sin z

private def H (z : ℂ) : ℂ :=
  ((2 / Real.pi : ℝ) : ℂ) * (z * Complex.sin z) + ((6 : ℝ) : ℂ) * Complex.cos z

private def K (z : ℂ) : ℂ :=
  ((2 / Real.cosh 10 : ℝ) : ℂ) * Complex.cos z -
  ((1 / Real.cosh 20 : ℝ) : ℂ) * Complex.cos (z + z)

def barrier (μ : ℝ) (z : ℂ) : ℂ :=
  ((-μ ^ 2 / 2 : ℝ) : ℂ) + ((μ * scale μ : ℝ) : ℂ) * (1 - H z) +
    ((2 * μ ^ 2 : ℝ) : ℂ) * K z

theorem barrier_entire (μ : ℝ) : Differentiable ℂ (barrier μ) := by
  unfold barrier H K
  fun_prop

theorem arg_entire (μ : ℝ) : Differentiable ℂ (arg μ) := by
  unfold arg
  fun_prop

theorem scale_pos {μ : ℝ} (h : 0 < μ) : 0 < scale μ := div_pos h (Real.cosh_pos _)

theorem scale_le {μ : ℝ} (h : 0 < μ) : scale μ ≤ μ :=
  div_le_self h.le (Real.one_le_cosh _)

theorem arg_zero (μ : ℝ) : arg μ 0 = 0 := by simp [arg]

theorem scale_mul_cosh (μ : ℝ) : scale μ * Real.cosh 10 = μ :=
  div_mul_cancel₀ _ (Real.cosh_pos _).ne'

private lemma sin_re (z : ℂ) : (Complex.sin z).re = Real.sin z.re * Real.cosh z.im := by
  rw [Complex.sin_eq]
  simp [Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.cosh_ofReal_re]

private lemma sin_im (z : ℂ) : (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
  rw [Complex.sin_eq]
  simp [Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sinh_ofReal_re]

private lemma cos_re (z : ℂ) : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
  rw [Complex.cos_eq]
  simp [Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.cosh_ofReal_re]

private lemma arg_re (μ : ℝ) (z : ℂ) :
    (arg μ z).re = scale μ * (Real.sin z.re * Real.cosh z.im) := by
  simp only [arg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sin_re]

private lemma arg_im (μ : ℝ) (z : ℂ) :
    (arg μ z).im = scale μ * (Real.cos z.re * Real.sinh z.im) := by
  simp only [arg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sin_im]

private lemma H_re (z : ℂ) : (H z).re =
    2 / Real.pi * (z.re * (Real.sin z.re * Real.cosh z.im) -
      z.im * (Real.cos z.re * Real.sinh z.im)) + 6 * (Real.cos z.re * Real.cosh z.im) := by
  simp only [H, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, sin_re, sin_im, cos_re]

private lemma K_re (z : ℂ) : (K z).re =
    2 / Real.cosh 10 * (Real.cos z.re * Real.cosh z.im) -
      1 / Real.cosh 20 * (Real.cos (2 * z.re) * Real.cosh (2 * z.im)) := by
  simp only [K, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, cos_re, Complex.add_re, Complex.add_im, two_mul]

private lemma barrier_re (μ : ℝ) (z : ℂ) :
    (barrier μ z).re = -μ ^ 2 / 2 + μ * scale μ * (1 - (H z).re) + 2 * μ ^ 2 * (K z).re := by
  simp only [barrier, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem center {μ : ℝ} (h : 0 < μ) :
    (barrier μ 0).re ≤ -μ ^ 2 / 2 - μ * scale μ := by
  have hh : (H 0).re = 6 := by simp [H_re]
  have hk : (K 0).re ≤ 2 / Real.cosh 10 := by
    have h20 := Real.cosh_pos 20
    simp only [K_re, Complex.zero_re, Complex.zero_im, mul_zero, Real.cos_zero, Real.cosh_zero,
      mul_one]
    exact sub_le_self _ (by positivity)
  rw [barrier_re, hh]
  calc
    _ ≤ -μ ^ 2 / 2 + μ * scale μ * (1 - 6) + 2 * μ ^ 2 * (2 / Real.cosh 10) := by
      gcongr
    _ = _ := by unfold scale; ring

private lemma trig_side {x : ℝ} (hx : |x| = Real.pi / 2) :
    Real.cos x = 0 ∧ |Real.sin x| = 1 ∧ x * Real.sin x = Real.pi / 2 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    simp [hx, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · rw [abs_of_nonpos h] at hx
    have he : x = -(Real.pi / 2) := by linarith
    simp [he, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem vertical {μ : ℝ} (h : 0 < μ) {z : ℂ}
    (hx : |z.re| = Real.pi / 2) (hy : |z.im| ≤ 10) :
    (arg μ z).im = 0 ∧ |(arg μ z).re| ≤ μ ∧
      -(μ - scale μ + |(arg μ z).re|)^2/2 ≤ (barrier μ z).re := by
  obtain ⟨hc, hs, hxs⟩ := trig_side hx
  have ha := scale_pos h
  have hv : |(arg μ z).re| = scale μ * Real.cosh z.im := by
    rw [arg_re, abs_mul, abs_mul, abs_of_pos ha, hs, abs_of_pos (Real.cosh_pos _), one_mul]
  have hh : (H z).re = Real.cosh z.im := by
    rw [H_re, hc, ← mul_assoc z.re, hxs]
    simp only [zero_mul, mul_zero, sub_zero, add_zero]
    field_simp
  have hk : 0 ≤ (K z).re := by
    rw [K_re, Real.cos_two_mul, hc]
    have hp := Real.cosh_pos 20
    have hq := Real.cosh_pos (2 * z.im)
    ring_nf
    positivity
  rw [hv, barrier_re, hh]
  refine ⟨by simp [arg_im, hc], ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left
      (Real.cosh_le_cosh.mpr (by simpa using hy : |z.im| ≤ |(10 : ℝ)|)) ha.le).trans_eq
        (scale_mul_cosh μ)
  · linarith only [sq_nonneg (scale μ * (Real.cosh z.im - 1)),
      mul_nonneg (show 0 ≤ 2 * μ^2 by positivity) hk]

/-- Quantitative estimate for the coefficient of cos x on the horizontal sides. -/
private lemma side_coefficient : 6 * Real.cosh 10 ≤ (2 / Real.pi) * 10 * Real.sinh 10 := by
  have he : (1024 : ℝ) ≤ Real.exp 10 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 10
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    exact hp
  have he' : Real.exp (-10) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hi : 6 * Real.pi * Real.cosh 10 ≤ 20 * Real.sinh 10 := by
    calc
      _ ≤ 6 * 3.15 * Real.cosh 10 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left Real.pi_lt_d2.le (by norm_num)) (Real.cosh_pos _).le
      _ ≤ _ := by rw [Real.cosh_eq, Real.sinh_eq]; linarith only [he, he']
  field_simp
  linarith only [hi]

private lemma H_top {z : ℂ} (hx : |z.re| ≤ Real.pi / 2) (hy : |z.im| = 10) :
    (H z).re ≤ Real.cosh 10 := by
  have hc := Real.cos_nonneg_of_mem_Icc (abs_le.mp hx)
  have hxs : z.re * Real.sin z.re ≤ Real.pi / 2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hx
  have hyc : Real.cosh z.im = Real.cosh 10 := by rw [← Real.cosh_abs, hy]
  have hys : z.im * Real.sinh z.im = 10 * Real.sinh 10 := by
    rcases le_total 0 z.im with hi | hi
    · rw [abs_of_nonneg hi] at hy
      rw [hy]
    · rw [abs_of_nonpos hi] at hy
      have he : z.im = -10 := by linarith
      rw [he, Real.sinh_neg]
      ring
  have hc10 := Real.cosh_pos 10
  calc
    (H z).re =
        (2 / Real.pi) * (z.re * Real.sin z.re) * Real.cosh 10 +
          (6 * Real.cosh 10 - (2 / Real.pi) * 10 * Real.sinh 10) * Real.cos z.re := by
      rw [H_re, hyc, mul_left_comm z.im, hys]
      ring
    _ ≤ (2 / Real.pi) * (z.re * Real.sin z.re) * Real.cosh 10 :=
      add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr side_coefficient) hc)
    _ ≤ (2 / Real.pi) * (Real.pi / 2) * Real.cosh 10 := by gcongr
    _ = _ := by field_simp

private lemma K_top {z : ℂ} (hx : |z.re| ≤ Real.pi / 2) (hy : |z.im| = 10) :
    1 ≤ (K z).re := by
  have hc := Real.cos_nonneg_of_mem_Icc (abs_le.mp hx)
  have hyc : Real.cosh z.im = Real.cosh 10 := by rw [← Real.cosh_abs, hy]
  have hyc' : Real.cosh (2 * z.im) = Real.cosh 20 := by
    rw [← Real.cosh_abs, abs_mul, hy]
    norm_num
  have h10 := Real.cosh_pos 10
  have h20 := Real.cosh_pos 20
  rw [K_re, hyc, hyc', show 2 / Real.cosh 10 * (Real.cos z.re * Real.cosh 10) =
    2 * Real.cos z.re by field_simp,
    show 1 / Real.cosh 20 * (Real.cos (2 * z.re) * Real.cosh 20) =
    Real.cos (2 * z.re) by field_simp, Real.cos_two_mul]
  linarith only [mul_nonneg hc (sub_nonneg.mpr (Real.cos_le_one z.re))]

theorem horizontal {μ : ℝ} (h : 0 < μ) {z : ℂ}
    (hx : |z.re| ≤ Real.pi / 2) (hy : |z.im| = 10) :
    |(arg μ z).im| ≤ μ ∧ μ^2/2 ≤ (barrier μ z).re := by
  have ha := scale_pos h
  constructor
  · rw [arg_im, abs_mul, abs_of_pos ha, abs_mul]
    have h1 : |Real.cos z.re| * |Real.sinh z.im| ≤ Real.cosh 10 := by
      apply (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      rw [Real.abs_sinh, hy]
      exact (Real.sinh_lt_cosh _).le
    exact (mul_le_mul_of_nonneg_left h1 ha.le).trans_eq (scale_mul_cosh μ)
  · rw [barrier_re]
    have hH := mul_le_mul_of_nonneg_left (H_top hx hy) (mul_pos h ha).le
    have hK := mul_le_mul_of_nonneg_left (K_top hx hy) (by positivity : 0 ≤ 2 * μ ^ 2)
    have he := congrArg (μ * ·) (scale_mul_cosh μ)
    linarith only [hH, hK, he, mul_pos h ha]

end StressGap
