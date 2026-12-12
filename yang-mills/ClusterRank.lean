import ClusterVector

/-! A low-rank Gram kernel with controlled trace and squared norm
provides a variational lower bound on two-slice purity. -/
noncomputable section
namespace Cluster
open MeasureTheory Slice

variable {X : Type} {k : ℕ+}

def trial (u : Fin k.val → X → ℝ) (x y : X) := ∑ i, u i x * u i y

variable [MeasurableSpace X]

def overlap (μ : Measure X) (v : X → X → ℝ) (u : Fin k.val → X → ℝ) :=
  ∫ x, ∫ y, v x y * trial (k:=k) u x y ∂μ ∂μ

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    [TopologicalSpace.MetrizableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {v : X → X → ℝ} {u : Fin k.val → X → ℝ}

omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
    [TopologicalSpace.MetrizableSpace X] in
theorem trial_cont (hu : ∀ i, Continuous (u i)) :
    Continuous (Function.uncurry (trial (k:=k) u)) :=
  continuous_finsetSum Finset.univ fun i _ =>
    ((hu i).comp continuous_fst).mul ((hu i).comp continuous_snd)

theorem overlap_sum (μ : Measure X) [IsProbabilityMeasure μ]
    (hv : Continuous (Function.uncurry v)) (hu : ∀ i, Continuous (u i)) :
    overlap (k:=k) μ v u = ∑ i, form μ v (u i) := by
  let F (i : Fin k.val) (p : X × X) := v p.1 p.2 * (u i p.1 * u i p.2)
  have hi (i) : Integrable (F i) (μ.prod μ) :=
    compact_int (hv.mul (((hu i).comp continuous_fst).mul ((hu i).comp continuous_snd)))
  have he : (∫ p : X × X, v p.1 p.2 * trial (k:=k) u p.1 p.2 ∂μ.prod μ) =
      overlap (k:=k) μ v u := integral_prod _ (compact_int (hv.mul (trial_cont hu)))
  rw [← he]
  simp only [trial, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => integral_prod _ (hi i)

private theorem gram_overlap (hv : State μ v) (hu : ∀ i, Continuous (u i))
    (hn : (∫ x, ∫ y, (trial (k:=k) u x y)^2 ∂μ ∂μ) ≤ 1) :
    (overlap (k:=k) μ (gram μ v) u)^2 ≤ purity μ v := by
  let G := Function.uncurry (gram μ v)
  let T := Function.uncurry (trial (k:=k) u)
  have hg : Continuous G := gram_cont hv
  have ht : Continuous T := trial_cont hu
  have h₁ : (∫ p, G p * T p ∂μ.prod μ) = overlap (k:=k) μ (gram μ v) u :=
    integral_prod _ (compact_int (hg.mul ht))
  have h₂ : (∫ p, (G p)^2 ∂μ.prod μ) = purity μ v := integral_prod _ (compact_int (hg.pow 2))
  have h₃ : (∫ p, (T p)^2 ∂μ.prod μ) ≤ 1 :=
    (integral_prod _ (compact_int (ht.pow 2))).trans_le hn
  rw [← h₁, ← h₂]
  exact (integral_cs (μ.prod μ) hg ht).trans
    (mul_le_of_le_one_right (integral_nonneg fun _ => sq_nonneg _) h₃)

theorem overlap_sq (hv : State μ v) (hu : ∀ i, Continuous (u i)) :
    (overlap (k:=k) μ v u)^2 ≤
      (∑ i, ∫ x, (u i x)^2 ∂μ) * overlap (k:=k) μ (gram μ v) u := by
  rw [overlap_sum μ hv.cont hu, overlap_sum μ (gram_cont hv) hu]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => integral_nonneg fun _ => sq_nonneg _)
    (fun i _ => form_nonneg hv (hu i)) (fun i _ => vector hv (hu i))

theorem rank (hv : State μ v) (hu : ∀ i, Continuous (u i))
    (ht : (∑ i, ∫ x, (u i x)^2 ∂μ) ≤ Real.sqrt (k.val:ℝ))
    (hn : (∫ x, ∫ y, (trial (k:=k) u x y)^2 ∂μ ∂μ) ≤ 1) :
    (overlap (k:=k) μ v u)^4 ≤ (k.val:ℝ) * purity μ v := by
  have hp : 0 ≤ overlap (k:=k) μ (gram μ v) u := by
    rw [overlap_sum μ (gram_cont hv) hu]
    exact Finset.sum_nonneg fun i _ => form_nonneg hv (hu i)
  have hs := (overlap_sq hv hu).trans (mul_le_mul_of_nonneg_right ht hp)
  have hq := pow_le_pow_left₀ (sq_nonneg _) hs 2
  rw [← pow_mul, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ k.val)] at hq
  exact hq.trans (mul_le_mul_of_nonneg_left (gram_overlap hv hu hn) (by positivity))

end Cluster
