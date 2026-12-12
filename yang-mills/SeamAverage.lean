import SeamLaw

/-! Expand the covariance of two seams into covariances of their
constituent observables, retaining the sign of each covariance. -/
noncomputable section
namespace Seam
open MeasureTheory

variable {X : Type} [MeasurableSpace X]

def cov (μ : Measure X) (W A B : X → ℝ) (s t : ℝ) (F G : X → ℝ) : ℝ :=
  tiltMean μ W A B s t (F * G) - tiltMean μ W A B s t F * tiltMean μ W A B s t G

private lemma cov_swap (μ : Measure X) (W A B : X → ℝ) (s t : ℝ) (F G : X → ℝ) :
    cov μ W A B s t F G = cov μ W A B s t G F := by
  unfold cov
  rw [mul_comm F G, mul_comm (tiltMean μ W A B s t F)]

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {W A B : X → ℝ}

private lemma tilt_sum (hW : Continuous W) (hA : Continuous A) (hB : Continuous B)
    (s t : ℝ) {I : Type} [Fintype I] (f : I → X → ℝ) (hf : ∀ i, Continuous (f i))
    (u : I → ℝ) (β : ℝ) {F : X → ℝ} (he : ∀ x, F x = β * ∑ i, u i * f i x) :
    tiltMean μ W A B s t F = β * ∑ i, u i * tiltMean μ W A B s t (f i) := by
  let ρ (x : X) := W x * Real.exp (s * A x + t * B x)
  have hρ : Continuous ρ := by unfold ρ; fun_prop
  have hint (i : I) : Integrable (fun x => u i * (ρ x * f i x)) μ :=
    ((hρ.mul (hf i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  have hfun : (fun x => ρ x * F x) = fun x => β * ∑ i, u i * (ρ x * f i x) := by
    funext x
    rw [he, mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  change (∫ x, ρ x * F x ∂μ) / tilt μ W A B s t = _
  rw [hfun, integral_const_mul, integral_finsetSum _ (fun i _ => hint i)]
  simp only [tiltMean, integral_const_mul, ← mul_div_assoc, ← Finset.sum_div, ρ]

private lemma cov_sum (hW : Continuous W) (hA : Continuous A) (hB : Continuous B)
    (s t : ℝ) {I : Type} [Fintype I] (f : I → X → ℝ) (hf : ∀ i, Continuous (f i))
    (u : I → ℝ) (β : ℝ) {F G : X → ℝ} (he : ∀ x, F x = β * ∑ i, u i * f i x)
    (hg : Continuous G) :
    cov μ W A B s t F G = β * ∑ i, u i * cov μ W A B s t (f i) G := by
  have heg (x : X) : (F * G) x = β * ∑ i, u i * (f i * G) x := by
    simp only [Pi.mul_apply, he, mul_assoc, Finset.sum_mul]
  unfold cov
  rw [tilt_sum μ hW hA hB s t (fun i => f i * G) (fun i => (hf i).mul hg) u β heg,
    tilt_sum μ hW hA hB s t f hf u β he]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]

theorem average (hW : Continuous W) (hA : Continuous A) (hB : Continuous B)
    (s t : ℝ) {I : Type} [Fintype I] (f : I → X → ℝ) (hf : ∀ i, Continuous (f i))
    (u v : I → ℝ) (β : ℝ) (he : ∀ x, A x = β * ∑ i, u i * f i x)
    (he' : ∀ x, B x = β * ∑ j, v j * f j x) :
    mixed μ W A B s t = β^2 * ∑ i, ∑ j, u i * v j * cov μ W A B s t (f i) (f j) := by
  change cov μ W A B s t A B = _
  rw [cov_sum μ hW hA hB s t f hf u β he hB, sq, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cov_swap, cov_sum μ hW hA hB s t f hf v β he' (hf i), mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, cov_swap _ _ _ _ _ _ (f j) (f i)]

theorem pair_bound {I : Type} [Fintype I] {u v : I → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) {F : I → I → ℝ} {D : ℝ}
    (hb : ∀ i j, 0 < u i → 0 < v j → F i j ≤ D) :
    (∑ i, ∑ j, u i * v j * F i j) ≤ (∑ i, u i) * (∑ j, v j) * D := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases (hu i).eq_or_lt with hz|hi
  · simp [← hz]
  rcases (hv j).eq_or_lt with hz|hj
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (hb i j hi hj) (mul_nonneg hi.le hj.le)

end Seam
