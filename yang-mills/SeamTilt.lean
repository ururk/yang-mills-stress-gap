import SeamLaw

/-! The rectangular difference of log partition functions equals the
covariance under one joint tilt, by two one-dimensional mean value theorems. -/
noncomputable section
namespace Seam
open MeasureTheory Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

private theorem moment_deriv {W A D F : X → ℝ} (hW : Continuous W)
    (ha : Continuous A) (hd : Continuous D) (hf : Continuous F) (s : ℝ) :
    HasDerivAt (fun u => ∫ x, W x * Real.exp (u * A x + D x) * F x ∂μ)
      (∫ x, W x * Real.exp (s * A x + D x) * (F x * A x) ∂μ) s := by
  let g (u : ℝ) (x : X) := W x * Real.exp (u * A x + D x) * F x
  let g' (u : ℝ) (x : X) := W x * Real.exp (u * A x + D x) * (F x * A x)
  let b (x : X) := |W x| * Real.exp ((|s|+1) * |A x| + D x) * (|F x| * |A x|)
  have hg (u : ℝ) : Continuous (g u) := by unfold g; fun_prop
  have hg' : Continuous (g' s) := by unfold g'; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hbound (x : X) (u : ℝ) (hu : u ∈ Metric.ball s 1) : ‖g' u x‖ ≤ b x := by
    have h : |u| ≤ |s| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hu
      linarith only [hu, abs_sub_abs_le_abs_sub u s]
    have he : u * A x ≤ (|s| + 1) * |A x| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _))
    simp only [g', b, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add_left he _)) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hder (x : X) (u : ℝ) : HasDerivAt (fun v => g v x) (g' u x) u := by
    have he := (((hasDerivAt_id' u).mul_const (A x)).add_const (D x)).exp
    convert! (he.const_mul (W x)).mul_const (F x) using 1
    unfold g'
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := g) (F' := g')
    (Metric.ball_mem_nhds s one_pos) (Eventually.of_forall fun u => (hg u).aestronglyMeasurable)
    ((hg s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hg'.aestronglyMeasurable (ae_of_all _ hbound)
    (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun x u _ => hder x u)).2

variable {W A B : X → ℝ}

theorem tilt_pos (hW : Continuous W) (hp : ∀ x, 0 < W x) (ha : Continuous A)
    (hb : Continuous B) (s t : ℝ) : 0 < tilt μ W A B s t := by
  have hc : Continuous (fun x => W x * Real.exp (s * A x + t * B x)) := by fun_prop
  have h (x : X) : 0 < W x * Real.exp (s * A x + t * B x) := mul_pos (hp x) (Real.exp_pos _)
  rw [tilt, integral_pos_iff_support_of_nonneg (fun x => (h x).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp [Function.support, (h _).ne']

private theorem first_deriv (hW : Continuous W) (hp : ∀ x, 0 < W x) (ha : Continuous A)
    (hb : Continuous B) (s t : ℝ) :
    HasDerivAt (fun u => Real.log (tilt μ W A B u t)) (tiltMean μ W A B s t A) s := by
  have h := moment_deriv μ hW ha (continuous_const.mul hb : Continuous (fun x => t * B x))
    (continuous_const : Continuous (fun _ : X => (1:ℝ))) s
  simp only [mul_one, one_mul] at h
  exact h.log (tilt_pos μ hW hp ha hb s t).ne'

private theorem second_deriv (hW : Continuous W) (hp : ∀ x, 0 < W x) (ha : Continuous A)
    (hb : Continuous B) (s t : ℝ) :
    HasDerivAt (fun v => tiltMean μ W A B s v A) (mixed μ W A B s t) t := by
  have hn := moment_deriv μ hW hb (continuous_const.mul ha : Continuous (fun x => s * A x)) ha t
  have hd := moment_deriv μ hW hb (continuous_const.mul ha : Continuous (fun x => s * A x))
    (continuous_const : Continuous (fun _ : X => (1:ℝ))) t
  simp only [Pi.mul_apply, add_comm (_ * B _) (s * A _), mul_one, one_mul] at hn hd
  have hp' := (tilt_pos μ hW hp ha hb s t).ne'
  convert! hn.div hd hp' using 1
  unfold mixed tiltMean
  simp only [Pi.mul_apply]
  unfold tilt at *
  field_simp

private theorem step (f d : ℝ → ℝ) (h : ∀ u, HasDerivAt f (d u) u) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1, f 1 - f 0 = d u := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun u => (h u).continuousAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one hc.continuousOn (fun u _ => h u)
  exact ⟨u, hu, by simpa using he.symm⟩

theorem rectangle (hW : Continuous W) (hp : ∀ x, 0 < W x) (ha : Continuous A)
    (hb : Continuous B) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      Real.log (tilt μ W A B 1 1) - Real.log (tilt μ W A B 1 0) -
        Real.log (tilt μ W A B 0 1) + Real.log (tilt μ W A B 0 0) = mixed μ W A B s t := by
  have h := first_deriv μ hW hp ha hb
  obtain ⟨s,hs,he⟩ := step
    (fun u => Real.log (tilt μ W A B u 1) - Real.log (tilt μ W A B u 0))
    (fun u => tiltMean μ W A B u 1 A - tiltMean μ W A B u 0 A)
    (fun u => (h u 1).sub (h u 0))
  obtain ⟨t,ht,hf⟩ := step (fun v => tiltMean μ W A B s v A)
    (mixed μ W A B s) (second_deriv μ hW hp ha hb s)
  exact ⟨s,hs,t,ht,by linarith only [he, hf]⟩

end Seam
