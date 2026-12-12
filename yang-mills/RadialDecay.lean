import Mathlib

/-!
The positive radial formula in RadialRepresentation implies an eighth-power
bound on the second difference. This file assumes the spectral formula and
integrability. The change of variables and the stress identities preceding
that formula are separate mathematical steps.
-/
noncomputable section
namespace StressPower
open MeasureTheory Set

/-- The radial variables are squared mass and scaled energy, in that order. -/
def radialMeasure (ρ : Measure ℝ) : Measure (ℝ × ℝ) :=
  (ρ.prod (volume : Measure ℝ)).restrict (Ici 0 ×ˢ Ici 0)

/-- The radial integrand, with the midpoint scale R. -/
def kernel (R : ℝ) (p : ℝ × ℝ) : ℝ :=
  (max (p.2 ^ 2 - R ^ 2 * p.1) 0) ^ (5 / 2 : ℝ) * Real.exp (-p.2) *
    (2 * R * Real.sinh (p.2 / (2 * R))) ^ 2

/-- The radial identity at each positive physical separation R - 1. -/
structure RadialRepresentation (ρ : Measure ℝ) (D : ℝ → ℝ) : Prop where
  integrable (R : ℝ) (hR : 1 < R) : Integrable (kernel R) (radialMeasure ρ)
  formula (R : ℝ) (hR : 1 < R) :
    R ^ 8 * D (R - 1) = ∫ p, kernel R p ∂radialMeasure ρ

private lemma convex_sinh : ConvexOn ℝ (Ici 0) Real.sinh := by
  refine convexOn_of_deriv2_nonneg' (convex_Ici _)
    Real.differentiable_sinh.differentiableOn ?_ ?_
  · rw [Real.deriv_sinh]
    exact Real.differentiable_cosh.differentiableOn
  · intro x hx
    change 0 ≤ deriv (deriv Real.sinh) x
    rw [Real.deriv_sinh, Real.deriv_cosh]
    exact Real.sinh_nonneg_iff.mpr hx

/-- Convexity at zero makes the scaled hyperbolic sine decrease with the scale. -/
lemma scaled_sinh_le {v R S : ℝ} (hv : 0 ≤ v) (hR : 0 < R) (hRS : R ≤ S) :
    2 * S * Real.sinh (v / (2 * S)) ≤ 2 * R * Real.sinh (v / (2 * R)) := by
  have hS := hR.trans_le hRS
  have hx : v / (2 * R) ∈ Ici (0 : ℝ) := mem_Ici.mpr (by positivity)
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
  have h := convex_sinh.2 hx h0 (div_nonneg hR.le hS.le)
    (sub_nonneg.mpr ((div_le_one hS).mpr hRS)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.sinh_zero] at h
  rw [show R / S * (v / (2 * R)) = v / (2 * S) by field_simp] at h
  calc
    _ ≤ 2 * S * (R / S * Real.sinh (v / (2 * R))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

lemma kernel_nonneg (R : ℝ) (p : ℝ × ℝ) : 0 ≤ kernel R p :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.exp_pos _).le)
    (sq_nonneg _)

lemma kernel_le {p : ℝ × ℝ} (hs : 0 ≤ p.1) (hv : 0 ≤ p.2)
    {R S : ℝ} (hR : 0 < R) (hRS : R ≤ S) : kernel S p ≤ kernel R p := by
  have hS := hR.trans_le hRS
  have hw := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRS 2) hs
  have hr : max (p.2 ^ 2 - S ^ 2 * p.1) 0 ≤ max (p.2 ^ 2 - R ^ 2 * p.1) 0 :=
    max_le_max (sub_le_sub_left hw _) le_rfl
  have hp := Real.rpow_le_rpow (le_max_right _ _) hr (by norm_num : (0 : ℝ) ≤ 5 / 2)
  have hn : 0 ≤ 2 * S * Real.sinh (p.2 / (2 * S)) :=
    mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (by positivity))
  exact mul_le_mul (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
    (pow_le_pow_left₀ hn (scaled_sinh_le hv hR hRS) 2) (sq_nonneg _)
    (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.exp_pos _).le)

variable {ρ : Measure ℝ} {D : ℝ → ℝ}

theorem RadialRepresentation.scaled_antitone (h : RadialRepresentation ρ D) :
    AntitoneOn (fun t : ℝ => (t + 1) ^ 8 * D t) (Ioi 0) := by
  intro u hu t ht hut
  have hu' : 1 < u + 1 := lt_add_of_pos_left _ (mem_Ioi.mp hu)
  have ht' : 1 < t + 1 := lt_add_of_pos_left _ (mem_Ioi.mp ht)
  have hm : (∫ p, kernel (t + 1) p ∂radialMeasure ρ) ≤
      ∫ p, kernel (u + 1) p ∂radialMeasure ρ := by
    apply integral_mono_ae (h.integrable _ ht') (h.integrable _ hu')
    unfold radialMeasure
    filter_upwards [ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)] with p hp
    exact kernel_le hp.1 hp.2 (zero_lt_one.trans hu') (add_le_add_left hut 1)
  simpa only [← h.formula _ ht', ← h.formula _ hu', add_sub_cancel_right] using hm

/-- The physical separation is t, so the second difference is centered at t + 1. -/
theorem RadialRepresentation.decay (h : RadialRepresentation ρ D)
    {u t : ℝ} (hu : 0 < u) (hut : u ≤ t) :
    0 ≤ D t ∧ D t ≤ ((u + 1) / (t + 1)) ^ 8 * D u := by
  have ht := hu.trans_le hut
  have ht' : 1 < t + 1 := lt_add_of_pos_left _ ht
  have hp : 0 < (t + 1) ^ 8 := by positivity
  constructor
  · have hn : 0 ≤ (t + 1) ^ 8 * D (t + 1 - 1) := by
      rw [h.formula _ ht']
      exact integral_nonneg (kernel_nonneg _)
    rw [add_sub_cancel_right] at hn
    exact nonneg_of_mul_nonneg_right hn hp
  · rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm (D t)]
    exact h.scaled_antitone (mem_Ioi.mpr hu) (mem_Ioi.mpr ht) hut

end StressPower
