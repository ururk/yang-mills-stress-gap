import MirrorDeriv
import MirrorForm

/-! A nonnegative weighted sum of local observables is controlled by
covariances of individual observables with their reflected copies. -/
noncomputable section
namespace Mirror
open MeasureTheory

private theorem weighted_sum {I : Type} [Fintype I] (u : I → ℝ) (hu : ∀ i, 0 ≤ u i)
    (F : I → I → ℝ) (hd : ∀ i j, 0 < u i → 0 < u j → 2 * F i j ≤ F i i + F j j) :
    (∑ i, ∑ j, u i * u j * F i j) ≤ (∑ i, u i) * ∑ i, u i * F i i := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  calc
    _ ≤ ∑ i, ∑ j, ((u i * F i i) * u j + u i * (u j * F j j)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rcases (hu i).eq_or_lt with hi|hi
      · simp [← hi]
      rcases (hu j).eq_or_lt with hj|hj
      · simp [← hj]
      linarith only [mul_le_mul_of_nonneg_left (hd i j hi hj) (mul_nonneg hi.le hj.le)]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {W A : X → ℝ} {θ : X → X}
    {r : X → X → Prop} {I : Type} [Fintype I]

/-- Use disjoint copies of the index set for the two reflected families. -/
private theorem expand (hp : RP μ W θ r) (hw : Continuous W) (ha : Continuous A)
    (s : ℝ) (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) (u : I → ℝ)
    (β : ℝ) (he : ∀ x, A x = β * ∑ i, u i * f i x) :
    Seam.mixed μ W A (A ∘ θ) s s =
      β^2 * ∑ i, ∑ j, u i * u j * Seam.cov μ W A (A ∘ θ) s s (f i) (f j ∘ θ) := by
  let g : I ⊕ I → X → ℝ := Sum.elim f (fun j => f j ∘ θ)
  let a : I ⊕ I → ℝ := Sum.elim u (fun _ => 0)
  let b : I ⊕ I → ℝ := Sum.elim (fun _ => 0) u
  have hg : ∀ i, Continuous (g i) := by
    rintro (i|j)
    · exact hf i
    exact (hf j).comp hp.cont
  have ea (x : X) : A x = β * ∑ i, a i * g i x := by
    simpa [Fintype.sum_sum_type, a, g] using he x
  have eb (x : X) : (A ∘ θ) x = β * ∑ i, b i * g i x := by
    simpa [Fintype.sum_sum_type, b, g] using he (θ x)
  simpa [Fintype.sum_sum_type, a, b, g] using
    Seam.average μ hw ha (ha.comp hp.cont) s s g hg a b β ea eb

theorem weighted (hp : RP μ W θ r) (hw : Continuous W) (hw' : ∀ x, 0 < W x)
    (ha : Continuous A) (hl : Local r A) (s : ℝ) (f : I → X → ℝ)
    (hf : ∀ i, Continuous (f i)) (u : I → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hlf : ∀ i, 0 < u i → Local r (f i)) (β : ℝ) (he : ∀ x, A x = β * ∑ i, u i * f i x) :
    Seam.mixed μ W A (A ∘ θ) s s ≤
      β^2 * (∑ i, u i) * ∑ i, u i * Seam.cov μ W A (A ∘ θ) s s (f i) (f i ∘ θ) := by
  rw [expand hp hw ha s f hf u β he, mul_assoc (β^2)]
  refine mul_le_mul_of_nonneg_left (weighted_sum u hu
    (fun i j => Seam.cov μ W A (A ∘ θ) s s (f i) (f j ∘ θ)) ?_) (sq_nonneg _)
  intro i j hi hj
  have h := form_twice hp hw (center_cont μ W θ ha (hf i) s)
    (center_local μ W θ hl (hlf i hi) s) (center_cont μ W θ ha (hf j) s)
    (center_local μ W θ hl (hlf j hj) s)
  rw [centered_cov hp hw hw' ha (hf i) (hf j), centered_cov hp hw hw' ha (hf i) (hf i),
    centered_cov hp hw hw' ha (hf j) (hf j)] at h
  exact h

end Mirror
