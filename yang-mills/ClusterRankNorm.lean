import ClusterRank

/-! For finite Gram kernels the trace bound follows from the squared
kernel norm by discarding the off-diagonal terms. -/
noncomputable section
namespace Cluster
open MeasureTheory Slice

variable {X : Type} {k : ℕ+} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] [TopologicalSpace.MetrizableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {v : X → X → ℝ} {u : Fin k.val → X → ℝ}

theorem trial_square (μ : Measure X) [IsProbabilityMeasure μ] (hu : ∀ i, Continuous (u i)) :
    (∫ x, ∫ y, (trial (k:=k) u x y)^2 ∂μ ∂μ) =
      ∑ i, ∑ j, (∫ x, u i x * u j x ∂μ)^2 := by
  have he : (∫ x, ∫ y, (trial (k:=k) u x y)^2 ∂μ ∂μ) =
      overlap (k:=k) μ (trial (k:=k) u) u := by simp only [overlap, sq]
  rw [he, overlap_sum μ (trial_cont hu) hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  let F (x y : X) := u i x * u i y
  have hf : Continuous (Function.uncurry F) :=
    ((hu i).comp continuous_fst).mul ((hu i).comp continuous_snd)
  have hi : form μ (trial (k:=k) u) (u i) = overlap (k:=k) μ F u := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  rw [hi, overlap_sum μ hf hu]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hxy (x y : X) : F x y * (u j x * u j y) = (u i x * u j x) * (u i y * u j y) :=
    mul_mul_mul_comm _ _ _ _
  simp_rw [form, hxy, integral_const_mul, integral_mul_const, sq]

theorem trial_trace (hu : ∀ i, Continuous (u i))
    (hn : (∫ x, ∫ y, (trial (k:=k) u x y)^2 ∂μ ∂μ) ≤ 1) :
    (∑ i, ∫ x, (u i x)^2 ∂μ) ≤ Real.sqrt (k.val:ℝ) := by
  let r (i : Fin k.val) := ∫ x, (u i x)^2 ∂μ
  rw [trial_square μ hu] at hn
  have hdiag : (∑ i, (r i)^2) ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hn
    have he : r i = ∫ x, u i x * u i x ∂μ := by simp only [r, sq]
    rw [he]
    exact Finset.single_le_sum (f:=fun j => (∫ x, u i x * u j x ∂μ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k.val => (1:ℝ)) r
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hc
  exact Real.le_sqrt_of_sq_le (hc.trans (mul_le_of_le_one_right (by positivity) hdiag))

theorem rank_norm (hv : State μ v) (hu : ∀ i, Continuous (u i))
    (hn : (∫ x, ∫ y, (trial (k:=k) u x y)^2 ∂μ ∂μ) ≤ 1) :
    (overlap (k:=k) μ v u)^4 ≤ (k.val:ℝ) * purity μ v :=
  rank hv hu (trial_trace hu hn) hn

end Cluster
