import SliceBase

/-! A positive symmetric kernel gives a normalized two-slice state. Its
purity is the four-step partition divided by the square of the two-step one. -/
noncomputable section
namespace Slice
open Thermal MeasureTheory
open scoped ComplexOrder

variable {X : Type} [TopologicalSpace X]

private theorem real_pair {K : Kernel X} (hs : Symmetric K) (hp : ∀ x y, 0 < K (x,y))
    (x y z : X) :
    K (x,y) * K (y,z) = (((K (x,y)).re * (K (z,y)).re : ℝ) : ℂ) := by
  have hr (a b : X) : K (a,b) = ((K (a,b)).re : ℂ) :=
    Complex.eq_re_of_ofReal_le (r := 0) (by simpa using (hp a b).le)
  rw [← hs y z, hr x y, hr z y, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_mul]

variable [MeasurableSpace X]

theorem partition_two (μ : Measure X) {K : Kernel X} (hs : Symmetric K)
    (hp : ∀ x y, 0 < K (x,y)) :
    partition μ K 2 = ∫ x, ∫ y, (K (x,y)).re^2 ∂μ ∂μ := by
  change (∫ x, ∫ y, K (x,y) * K (y,x) ∂μ ∂μ).re = _
  simp only [real_pair hs hp, integral_complex_ofReal, Complex.ofReal_re, sq]

theorem wave_state (μ : Measure X) {K : Kernel X}
    (hs : Symmetric K) (hp : ∀ x y, 0 < K (x,y)) (hz : 0 < partition μ K 2) :
    State μ (wave μ K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Complex.continuous_re.comp K.continuous).div_const _
  · exact fun x y => div_pos (Complex.pos_iff.mp (hp x y)).1 (Real.sqrt_pos_of_pos hz)
  · intro x y
    unfold wave
    rw [← hs x y, Complex.star_def, Complex.conj_re]
  · simp only [wave, div_pow, Real.sq_sqrt hz.le, integral_div]
    rw [← partition_two μ hs hp, div_self hz.ne']

variable [CompactSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

theorem partition_four {K : Kernel X} (hs : Symmetric K) (hp : ∀ x y, 0 < K (x,y)) :
    partition μ K 4 = purity μ (fun x y => (K (x,y)).re) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let v (x y : X) := (K (x,y)).re
  have hg (z x : X) : (∫ t, K (z,t) * K (t,x) ∂μ) = (gram μ v x z : ℂ) := by
    simp only [real_pair hs hp, integral_complex_ofReal, gram, v,
      mul_comm (K (z,_)).re (K (x,_)).re]
  have he (x y : X) :
      K (x,y) * (∫ z, K (y,z) * (∫ t, K (z,t) * K (t,x) ∂μ) ∂μ) =
        ((∫ z, v x y * v z y * gram μ v x z ∂μ : ℝ) : ℂ) := by
    rw [← integral_const_mul, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← mul_assoc, real_pair hs hp, hg, ← Complex.ofReal_mul]
  change (∫ x, ∫ y, K (x,y) * (∫ z, K (y,z) * (∫ t, K (z,t) * K (t,x) ∂μ) ∂μ) ∂μ ∂μ).re =
    purity μ v
  simp only [he, integral_complex_ofReal, Complex.ofReal_re, purity]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hc : Continuous (gram μ v x) := by
    have hh := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun z y => v x y * v z y) (by unfold Function.uncurry v; fun_prop) isCompact_univ
    rw [Measure.restrict_univ] at hh
    exact hh
  have hh : Continuous (fun p : X × X => v x p.1 * v p.2 p.1 * gram μ v x p.2) := by
    exact Continuous.mul (by unfold v; fun_prop) (hc.comp continuous_snd)
  dsimp only
  rw [integral_integral_swap (μ := μ) (ν := μ)
    (f := fun y z => v x y * v z y * gram μ v x z)
    (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [integral_mul_const, sq]
  rfl

theorem wave_purity {K : Kernel X} (hs : Symmetric K) (hp : ∀ x y, 0 < K (x,y))
    (hz : 0 < partition μ K 2) :
    purity μ (wave μ K) = partition μ K 4 / (partition μ K 2)^2 := by
  rw [partition_four μ hs hp]
  simp only [purity, gram, wave, div_mul_div_comm, ← sq, Real.sq_sqrt hz.le,
    div_pow, integral_div]

end Slice
