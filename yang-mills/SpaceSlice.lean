import Causal
import YangMills.Geometry

/-! Partial spatial Fourier transform of a continuous commutator in three dimensions.
The exponent uses angular frequency along the first spatial axis. -/

noncomputable section
namespace StressGap
open Filter MeasureTheory Set Metric
open YangMills (Space)
open scoped Topology

/-- A fixed increase of the cone radius accommodates the smearing regions. -/
structure LightCone (K : ℝ × Space → ℂ) : Prop where
  continuous : Continuous K
  support : ∃ r : ℝ, 0 ≤ r ∧ ∀ s x, |s| + r < ‖x‖ → K (s, x) = 0
  polynomial : ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ s x, ‖K (s, x)‖ ≤ C * (1 + |s| + ‖x‖)^d

def spatialIntegrand (K : ℝ × Space → ℂ) (s : ℝ) (x : Space) (p : ℂ) : ℂ :=
  K (s, x) * Complex.exp (-Complex.I * p * (x 0 : ℂ))

def spatialSlice (K : ℝ × Space → ℂ) : Slice :=
  fun s p => ∫ x : Space, spatialIntegrand K s x p

@[simp]
theorem spatialSlice_zero (K : ℝ × Space → ℂ) (s : ℝ) :
    spatialSlice K s 0 = ∫ x : Space, K (s, x) := by
  simp [spatialSlice, spatialIntegrand]

namespace LightCone

variable {K : ℝ × Space → ℂ}

private def envelope (r C : ℝ) (d : ℕ) (t R : ℝ) : Space → ℝ :=
  (closedBall (0 : Space) (1 + r + t)).indicator
    (fun _ => C * (2 * (1 + r + t))^d * Real.exp (R * (1 + r + t)))

private lemma envelope_integrable (r C : ℝ) (d : ℕ) (t R : ℝ) :
    Integrable (envelope r C d t R) :=
  (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
    measurableSet_closedBall

private lemma space_bound {r C : ℝ} {d : ℕ} (hr : 0 ≤ r) (hC : 0 < C)
    (hloc : ∀ s x, |s| + r < ‖x‖ → K (s, x) = 0)
    (hpoly : ∀ s x, ‖K (s, x)‖ ≤ C * (1 + |s| + ‖x‖)^d)
    {s t R : ℝ} {p : ℂ} (hs : |s| ≤ t) (hp : |p.im| ≤ R) (x : Space) :
    ‖spatialIntegrand K s x p‖ ≤ envelope r C d t R x := by
  unfold envelope
  have hR := (abs_nonneg _).trans hp
  have ht := (abs_nonneg _).trans hs
  by_cases hx : x ∈ closedBall (0 : Space) (1 + r + t)
  · rw [indicator_of_mem hx, spatialIntegrand, norm_mul, Complex.norm_exp]
    rw [mem_closedBall, dist_zero_right] at hx
    refine mul_le_mul ((hpoly s x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) d) hC.le)) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)
    have hx0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    rw [show (-Complex.I * p * (x 0 : ℂ)).re = p.im * x 0 by simp [Complex.mul_re]]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul hp (hx0.trans hx) (abs_nonneg _) hR))
  · rw [indicator_of_notMem hx, spatialIntegrand]
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    rw [hloc s x (by linarith), zero_mul, norm_zero]

private lemma integrand_measurable (h : LightCone K) (s : ℝ) (p : ℂ) :
    AEStronglyMeasurable (fun x => spatialIntegrand K s x p) volume := by
  have hK := h.continuous
  apply Continuous.aestronglyMeasurable
  unfold spatialIntegrand
  fun_prop

theorem spatial_integrable (h : LightCone K) (s : ℝ) (p : ℂ) :
    Integrable (fun x => spatialIntegrand K s x p) := by
  obtain ⟨r, hr, hsupp⟩ := h.support
  obtain ⟨C, hC, d, hpoly⟩ := h.polynomial
  exact (envelope_integrable r C d |s| |p.im|).mono' (h.integrand_measurable s p)
    (ae_of_all _ (space_bound hr hC hsupp hpoly le_rfl le_rfl))

theorem integrable (h : LightCone K) (s : ℝ) : Integrable (fun x : Space => K (s, x)) := by
  simpa [spatialIntegrand] using h.spatial_integrable s 0

theorem spatial_continuous (h : LightCone K) (p : ℂ) :
    Continuous (fun s => spatialSlice K s p) := by
  obtain ⟨r, hr, hsupp⟩ := h.support
  obtain ⟨C, hC, d, hpoly⟩ := h.polynomial
  rw [continuous_iff_continuousAt]
  intro s₀
  refine continuousAt_of_dominated (F := fun s x => spatialIntegrand K s x p) (μ := volume)
    (Eventually.of_forall fun s => h.integrand_measurable s p) ?_
    (envelope_integrable r C d (|s₀| + 1) |p.im|) ?_
  · have hev : ∀ᶠ s : ℝ in 𝓝 s₀, |s| < |s₀| + 1 :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev] with s hs
    exact ae_of_all _ (space_bound hr hC hsupp hpoly hs.le le_rfl)
  · have hK := h.continuous
    refine ae_of_all _ (fun x => ?_)
    unfold spatialIntegrand
    fun_prop

theorem spatial_entire (h : LightCone K) (s : ℝ) :
    Differentiable ℂ (spatialSlice K s) := by
  obtain ⟨r, hr, hsupp⟩ := h.support
  obtain ⟨C, hC, d, hpoly⟩ := h.polynomial
  refine entire_integral (ν := volume) (spatialIntegrand K s) (h.integrand_measurable s) ?_ ?_
  · intro x
    unfold spatialIntegrand
    fun_prop
  · intro R _
    exact ⟨_, envelope_integrable r C d |s| R,
      fun x _ hp => space_bound hr hC hsupp hpoly le_rfl hp x⟩

private lemma absorb_polynomial {u δ : ℝ} (hu : 0 ≤ u) (hδ : 0 < δ) (k : ℕ) :
    u^k ≤ ((k.factorial : ℝ) / δ^k) * Real.exp (δ*u) := by
  have he := Real.pow_div_factorial_le_exp (δ*u) (by positivity) k
  rw [mul_pow, div_le_iff₀ (by positivity)] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  simpa only [mul_comm] using he

/-- Integrating over the spatial ball increases the power of the radius
by the spatial dimension and preserves the exponential factor. -/
theorem spatial_bound (h : LightCone K) :
    ∃ (A : ℝ) (k : ℕ) (r : ℝ), 0 ≤ A ∧ 0 ≤ r ∧
    ∀ (s : ℝ) (p : ℂ) (R : ℝ), |p.im| ≤ R →
      ‖spatialSlice K s p‖ ≤ A * (1 + r + |s|)^k * Real.exp (R * (1 + r + |s|)) := by
  obtain ⟨r, hr, hsupp⟩ := h.support
  obtain ⟨C, hC, d, hpoly⟩ := h.polynomial
  let V := volume.real (closedBall (0 : Space) 1)
  let A := V * C * 2^d
  let k := Module.finrank ℝ Space + d
  have hV : 0 ≤ V := measureReal_nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A, k, r, hA, hr, ?_⟩
  intro s p R hp
  let u := 1 + r + |s|
  have hu : 0 ≤ u := by unfold u; positivity
  have hmain := norm_integral_le_of_norm_le (envelope_integrable r C d |s| R)
    (f := fun x => spatialIntegrand K s x p)
    (ae_of_all _ (space_bound hr hC hsupp hpoly le_rfl hp))
  unfold envelope at hmain
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
    Measure.addHaar_real_closedBall' _ _ hu] at hmain
  refine hmain.trans (le_of_eq ?_)
  unfold A k V
  rw [pow_add, mul_pow]
  ring

/-- All real frequencies have the same time growth bound. -/
theorem real_polynomial (h : LightCone K) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ s p : ℝ,
      ‖spatialSlice K s (p : ℂ)‖ ≤ C * (1 + |s|)^d := by
  obtain ⟨A, k, r, hA, hr, hbound⟩ := h.spatial_bound
  refine ⟨A * (1 + r)^k, k, by positivity, ?_⟩
  intro s p
  have he := hbound s p 0 (by simp)
  rw [zero_mul, Real.exp_zero, mul_one] at he
  rw [mul_assoc, ← mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by nlinarith [mul_nonneg hr (abs_nonneg s)]) k) hA)

theorem spatial_abs_polynomial (h : LightCone K) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ s,
      (∫ x : Space, ‖K (s, x)‖) ≤ C * (1 + |s|)^d := by
  have hnorm : LightCone (fun y => (‖K y‖ : ℂ)) := by
    refine ⟨Complex.continuous_ofReal.comp h.continuous.norm, ?_, ?_⟩
    · obtain ⟨r, hr, hsupp⟩ := h.support
      exact ⟨r, hr, fun s x hx => by simp [hsupp s x hx]⟩
    · obtain ⟨C, hC, d, hpoly⟩ := h.polynomial
      exact ⟨C, hC, d, fun s x => by simpa using hpoly s x⟩
  obtain ⟨C, d, hC, hb⟩ := hnorm.real_polynomial
  refine ⟨C, d, hC, fun s => ?_⟩
  have he := hb s 0
  rw [Complex.ofReal_zero, spatialSlice_zero, integral_complex_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] at he
  exact he

/-- An arbitrary increase of the strip width absorbs the polynomial factor. -/
theorem spatial_growth (h : LightCone K) (R δ : ℝ) (_hR : 0 < R) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : ℝ) (p : ℂ), |p.im| ≤ R →
      ‖spatialSlice K s p‖ ≤ B * Real.exp ((R + δ) * |s|) := by
  obtain ⟨A, k, r, hA, hr, hbound⟩ := h.spatial_bound
  let b := (k.factorial : ℝ) / δ^k
  have hb : 0 < b := by unfold b; positivity
  refine ⟨A * b * Real.exp ((R + δ) * (1 + r)) + 1, by positivity, ?_⟩
  intro s p hp
  let u := 1 + r + |s|
  have hu : 0 ≤ u := by unfold u; positivity
  refine (hbound s p R hp).trans ?_
  calc
    A * u^k * Real.exp (R*u) ≤ A * (b * Real.exp (δ*u)) * Real.exp (R*u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (absorb_polynomial hu hδ k) hA) (Real.exp_pos _).le
    _ = A * b * Real.exp ((R + δ) * (1 + r)) * Real.exp ((R + δ) * |s|) := by
      rw [← mul_assoc A, mul_assoc (A*b), mul_assoc (A*b) (Real.exp ((R+δ)*(1+r))),
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      unfold u
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (Real.exp_pos _).le

theorem causal (h : LightCone K) : Causal (spatialSlice K) :=
  ⟨h.spatial_continuous, h.spatial_entire, h.spatial_growth⟩

end LightCone
end StressGap
