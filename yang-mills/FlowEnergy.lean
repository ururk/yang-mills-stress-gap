import ScaleUnits

/-! Variation of the two-cube pressure test with the bare coupling. -/
noncomputable section
namespace Flow
open YangMills MeasureTheory Filter
open scoped WilsonCut Topology

variable {g : GaugeGroup}

/-- Expected total Wilson energy per lattice site on the cube of side 2t. -/
def density (μ : Measure g.image) (β : ℝ) (t : ℕ) : ℝ :=
  let l := Rect.sizes 1 (Pressure.cube t)
  (∫ U : Rect.Configuration g l,
    Real.exp (-β * Rect.wilsonEnergy U) * Rect.wilsonEnergy U ∂(Rect.prior g l μ)) /
    Rect.normalizer μ l β / (2 * (t : ℝ))^4

def response (μ : Measure g.image) (t : ℕ) (β : ℝ) : ℝ :=
  16 * (2 * (t : ℝ))^4 * (density μ β (2*t) - density μ β t)

private theorem laplace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (E : X → ℝ) (he : Continuous E) (β : ℝ) :
    HasDerivAt (fun b : ℝ => ∫ x, Real.exp (-b * E x) ∂ν)
      (-(∫ x, Real.exp (-β * E x) * E x ∂ν)) β := by
  let F (b : ℝ) (x : X) := Real.exp (-b * E x)
  let F' (b : ℝ) (x : X) := -(F b x * E x)
  let B (x : X) := Real.exp ((|β| + 1) * |E x|) * |E x|
  have hc (b : ℝ) : Continuous (F b) := (continuous_const.mul he).rexp
  have hb : Continuous B := (continuous_const.mul he.abs).rexp.mul he.abs
  have hm (x : X) (b : ℝ) (h : b ∈ Metric.ball β 1) : ‖F' b x‖ ≤ B x := by
    have h1 : |b| ≤ |β| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at h
      linarith only [h, abs_sub_abs_le_abs_sub b β]
    have h2 : -b * E x ≤ (|β| + 1) * |E x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    simp only [F', F, B, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) (abs_nonneg _)
  have hd (x : X) (b : ℝ) : HasDerivAt (fun a => F a x) (F' b x) b := by
    simpa only [F', F, Pi.neg_apply, neg_mul, one_mul, mul_neg] using
      ((hasDerivAt_id' b).neg.mul_const (E x)).exp
  rw [← integral_neg]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := F) (F' := F')
    (Metric.ball_mem_nhds β one_pos) (Eventually.of_forall fun b => (hc b).aestronglyMeasurable)
    ((hc β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hc β).mul he).neg.aestronglyMeasurable (ae_of_all _ hm)
    (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun x b _ => hd x b)).2

private theorem cube_deriv (μ : Measure g.image) [IsProbabilityMeasure μ]
    {t : ℕ} (ht : 2 ≤ t) (β : ℝ) :
    HasDerivAt (fun b => Rect.logZ μ b 1 (Pressure.cube t))
      (-(2*(t:ℝ))^4 * density μ β t) β := by
  let l := Rect.sizes 1 (Pressure.cube t)
  have h := (laplace (Rect.prior g l μ) Rect.wilsonEnergy (Rect.continuous_energy g l) β).log
    (Rect.positive μ β l).ne'
  have h0 : (2*(t:ℝ))^4 ≠ 0 := by
    have : 0 < t := by omega
    positivity
  unfold density
  dsimp only
  rw [neg_mul, mul_div_cancel₀ _ h0]
  rw [neg_div] at h
  exact h

theorem derivative (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {t : ℕ} (ht : 2 ≤ t) (β : ℝ) :
    HasDerivAt (fun b => Physical.drop μ b t) (response μ t β) β := by
  have h := ((cube_deriv μ ht β).const_mul 16).sub
    (cube_deriv μ (t := 2*t) (by omega) β)
  have he : response μ t β =
      16 * (-(2 * (t:ℝ))^4 * density μ β t) -
        (-(2 * ((2*t:ℕ):ℝ))^4 * density μ β (2*t)) := by
    unfold response
    push_cast
    ring
  rw [he]
  exact h

theorem zero (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (t : ℕ) : Physical.drop μ 0 t = 0 := by
  simp [Physical.drop, Pressure.test, Rect.logZ, Rect.normalizer]

end Flow
