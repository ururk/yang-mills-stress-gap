import ApproxIdentity
import SpatialAverage

/-! A compact nonnegative test separating the three spatial coordinates
from time, with both factors individually normalized. -/
noncomputable section
namespace WilsonPair

open YangMills MeasureTheory StressGap
open scoped ContDiff

private def splitSpacetime : Spacetime ≃ₗᵢ[ℝ] WithLp 2 (Space × ℝ) where
  toFun y := WithLp.toLp 2 (spatial y, YangMills.time y)
  invFun z := StressGap.join (z.snd, z.fst)
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv z := by
    change WithLp.toLp 2 (spatial (StressGap.join (z.snd,z.fst)),
      YangMills.time (StressGap.join (z.snd,z.fst))) = z
    rw [spatial_join, time_join]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      spacetime_norm_sq]
    change ‖spatial y‖ ^ 2 + ‖YangMills.time y‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]

theorem product_test : ∃ f : YangMills.TestFunction, HasCompactSupport ⇑f ∧
    (∀ y, 0 ≤ (f y).re) ∧ (∀ y, ((f y).re : ℂ) = f y) ∧ (∫ y, f y) = 1 ∧
    AdmitsSpatialAverage f := by
  let g := unitBump Space 0
  let h := unitBump ℝ 0
  let m (y : Spacetime) := g (spatial y) * h (YangMills.time y)
  have hs : ContDiff ℝ ∞ spatial := by
    rw [contDiff_euclidean]
    intro i
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Axis => ℝ) i.castSucc).contDiff
  have ht : ContDiff ℝ ∞ YangMills.time :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Axis => ℝ) timeAxis).contDiff
  have hm : ContDiff ℝ ∞ m := (g.smooth'.comp hs).mul (h.smooth'.comp ht)
  have hc : HasCompactSupport m := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Spacetime) 2)
    intro y hy
    have hg : ‖spatial y‖ < 1 := by
      have hne : g (spatial y) ≠ 0 := left_ne_zero_of_mul hy
      simpa using unitBump_bound Space 0 hne
    have hh : |YangMills.time y| < 1 := by
      have hne : h (YangMills.time y) ≠ 0 := right_ne_zero_of_mul hy
      simpa [Real.norm_eq_abs] using unitBump_bound ℝ 0 hne
    rw [Metric.mem_closedBall, dist_zero_right]
    have hn := spacetime_norm_sq y
    rw [← sq_abs (YangMills.time y)] at hn
    nlinarith [norm_nonneg (spatial y), abs_nonneg (YangMills.time y)]
  let f := hc.toSchwartzMap hm
  have hi : (∫ t, h t) = 1 := unitBump_integral ℝ 0
  have gi : (∫ x, g x) = 1 := unitBump_integral Space 0
  refine ⟨f, hc, ?_, ?_, ?_, product_average h g (unitBump_compact ℝ 0)
    (unitBump_real ℝ 0) hi (unitBump_compact Space 0) gi f (fun _ => rfl)⟩
  · intro y
    change 0 ≤ (g (spatial y) * h (YangMills.time y)).re
    rw [show g (spatial y) = ((g (spatial y)).re : ℂ) from (unitBump_real _ _ _).symm,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (unitBump_nonneg _ _ _) (unitBump_nonneg _ _ _)
  · intro y
    change ((g (spatial y) * h (YangMills.time y)).re : ℂ) = _
    rw [show g (spatial y) = ((g (spatial y)).re : ℂ) from (unitBump_real _ _ _).symm,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_mul]
    exact congrArg₂ (· * ·) (unitBump_real _ _ _) (unitBump_real _ _ _)
  · calc
      _ = ∫ z : WithLp 2 (Space × ℝ), g z.fst * h z.snd :=
        splitSpacetime.measurePreserving.integral_comp
          splitSpacetime.toHomeomorph.measurableEmbedding (fun z => g z.fst * h z.snd)
      _ = ∫ z : Space × ℝ, g z.1 * h z.2 :=
        (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Space ℝ).integral_comp'
          (fun z => g z.1 * h z.2)
      _ = 1 := by rw [Measure.volume_eq_prod, integral_prod_mul, gi, hi, one_mul]

end WilsonPair
