/-
Adapted from https://github.com/yang-mills-group/OpenAI-YM-20261104
commit c1bb5a5566b2bad9d593980d470439f815895317, lean/YM/TraceExtension/Wick/
PolynomialField.lean and Refute.lean. Uses the public mass-shell types directly,
omits the momentum-test development and generalizes to arbitrary functions
with a nonzero complex logarithmic asymptotic coefficient.
Apache License 2.0. See YangMills/LICENSE and YangMills/NOTICE.

field_value adapts the radial change of variables and density calculation in
integral_fun_norm_addHaar from Mathlib/MeasureTheory/Constructions/HaarToSphere.lean.
Authors: Yury Kudryashov. Copyright (c) 2023 Yury Kudryashov. All rights reserved.
Released under Apache License 2.0. See YangMills/NOTICE.
-/
import WickMassive
import WickLog
import YangMills.CorrelationHierarchy

/-! # The logarithmic trace asymptotic excludes finite Wick profiles

The only input from a given phase is a nonzero limit after multiplying by
`r^8 * log(1/r)^2`. Radial integration reduces each public mass-shell kernel
to one of the moments from `WickMassive`. Finite sums and products preserve
the expansion property, so `WickLog` forces any such limit to vanish. -/
noncomputable section
namespace November.Wick
open YangMills YangMills.Hierarchy Set Filter Function Metric MeasureTheory Measure
open scoped Topology BigOperators NNReal ENNReal Classical

variable (L : Mode)

private abbrev S2 := sphere (0 : Space) 1
private def angular := ∫ p : S2, L.numerator p ∂(volume (α := Space)).toSphere
private def wheel := homeomorphUnitSphereProd Space
private def radial (s x : ℝ) :=
  1 / (2 * freq L.mass x) * freq L.mass x ^ L.timeOrder * x ^ L.spatialOrder *
    Real.exp (-s * freq L.mass x)

private lemma turning : MeasurePreserving wheel
    ((volume (α := Space)).comap Subtype.val)
    ((volume (α := Space)).toSphere.prod (volumeIoiPow 2)) := by
  convert MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd
    (volume (α := Space)) using 1
  · rfl
  rw [show Module.finrank ℝ Space = 3 from finrank_euclideanSpace_fin]

private lemma revolve (s) (p : S2) (v : Ioi (0 : ℝ)) :
    L.kernel s (wheel.symm (p, v)) = L.numerator p * radial L s v.val := by
  have he : ‖p.val‖ = 1 := by simp
  change L.kernel s (v.val • p.val) = _
  unfold Mode.kernel radial freq
  rw [L.homogeneous _ _ v.property, norm_smul, Real.norm_of_nonneg (le_of_lt v.property),
    he, mul_one]
  ring

private lemma swing (s : ℝ) (p : ({0}ᶜ : Set Space)) :
    L.kernel s p = L.numerator (wheel p).fst * radial L s (wheel p).2 := by
  rw [← revolve L s _ _, Prod.eta, Homeomorph.symm_apply_apply]

private lemma rays (s : ℝ) (x : Ioi (0 : ℝ)) :
    Real.toNNReal ((x : ℝ)^2) • radial L s x =
      (2 : ℝ)⁻¹ * stream L.mass L.spatialOrder L.timeOrder s x := by
  have hv : 0 < x.val := x.property
  rw [NNReal.smul_def, Real.coe_toNNReal _ (by positivity), smul_eq_mul]
  unfold radial stream
  have he := freq_pos L.mass hv
  field_simp
  ring

private lemma field_value (s : ℝ) :
    (∫ p : Space, L.kernel s p) =
      angular L * (2 : ℝ)⁻¹ * moment L.mass L.spatialOrder L.timeOrder s := by
  let f : S2 → ℝ := L.numerator ∘ Subtype.val
  calc
    _ = ∫ p : ({0}ᶜ : Set Space), L.kernel s p ∂volume.comap Subtype.val := by
      rw [integral_subtype_comap]
      · simp
      · measurability
    _ = ∫ p : S2 × Ioi (0 : ℝ), f p.1 * radial L s p.2
        ∂(volume (α := Space)).toSphere.prod (volumeIoiPow 2) := by
      apply Eq.trans _ (turning.integral_comp wheel.measurableEmbedding _)
      apply integral_congr_ae
      exact ae_of_all _ (swing L s)
    _ = _ := by
      rw [integral_prod_mul f (fun x : Ioi (0 : ℝ) => radial L s x)]
      change angular L * _ = _
      rw [mul_assoc]
      congr 1
      unfold volumeIoiPow ENNReal.ofReal
      rw [integral_withDensity_eq_integral_smul]
      · simp_rw [rays]
        rw [integral_const_mul, integral_subtype_comap measurableSet_Ioi]
        rfl
      exact (measurable_subtype_coe.pow_const _).real_toNNReal

private def euclidean (W : Track) (s : ℝ) := ∏ i, ∫ p, (W.modes i).kernel s p

private lemma moments_expand (W : Track) : Expands (euclidean W) := by
  let f i := fun s : ℝ => ∫ p, (W.modes i).kernel s p
  have he (i : Fin W.n) : Expands (f i) := by
    let m := W.modes i
    rw [show f i = (angular m * (2 : ℝ)⁻¹) • moment m.mass m.spatialOrder m.timeOrder
      from funext (field_value m)]
    exact Expands.scale (moment_expands _ _ _) _
  have hv (x : Finset (Fin W.n)) : Expands (∏ i ∈ x, f i) := by
    induction x using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact own one_board
    | insert i s h ih => rw [Finset.prod_insert h]; exact (he i).mult ih
  convert hv Finset.univ using 1
  ext p
  rw [Finset.prod_apply]
  rfl

private lemma real_profile (z : ℂ) (x : List (ℂ × Track)) :
    Expands (fun p => (z * wickProfile x p).re) := by
  induction x with
  | nil =>
    simp only [wickProfile, List.map_nil, List.sum_nil, mul_zero, Complex.zero_re]
    exact own board.zero_mem
  | cons y l ih =>
    change Expands (fun p => (z * (y.1 * (euclidean y.2 p : ℂ) + wickProfile l p)).re)
    simp only [mul_add, ← mul_assoc, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact Expands.plus (Expands.scale (moments_expand y.2) (z * y.1).re) ih

/-- No finite Wick profile can have a nonzero complex logarithmic trace limit. -/
theorem euclidean_excludes_ne {f : ℝ → ℂ} {A : ℂ}
    (ht : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • f r) (𝓝[>] 0) (𝓝 A))
    (hA : A ≠ 0) (t : List (ℂ × Track)) : ¬ f =ᶠ[𝓝[>] 0] wickProfile t := by
  intro h
  have he := (Complex.continuous_re.tendsto _).comp (ht.const_mul A⁻¹)
  rw [inv_mul_cancel₀ hA, Complex.one_re] at he
  apply one_ne_zero (α := ℝ)
  apply no_powerlog (real_profile A⁻¹ t 0)
  apply he.congr'
  filter_upwards [h] with r hr
  rw [comp_apply, hr, mul_smul_comm, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Specialization to the positive real amplitude in the public trace test. -/
theorem euclidean_excludes {f : ℝ → ℂ} {A : ℝ}
    (ht : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • f r) (𝓝[>] 0) (𝓝 (A : ℂ)))
    (hA : 0 < A) (t : List (ℂ × Track)) : ¬ f =ᶠ[𝓝[>] 0] wickProfile t :=
  euclidean_excludes_ne ht (Complex.ofReal_ne_zero.mpr hA.ne') t

end November.Wick
