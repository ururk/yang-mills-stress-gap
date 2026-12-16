import ThermalKernel

/-! A transfer cycle with two possibly different marked strips.
In the diagonal basis its second difference is a real bilinear form. -/
noncomputable section
namespace Count
open Thermal MeasureTheory

variable {X : Type} [TopologicalSpace X]

def mixedWord (K M R : Kernel X) (H j : ℕ) :=
  List.replicate (H-1-j) K ++ [M] ++ List.replicate (j-1) K ++ [R]

theorem mixed_self (K M : Kernel X) (H j : ℕ) :
    mixedWord K M M H j = pairWord K M H j := rfl

theorem mixed_eq [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (G : Grid X) (K M R : Kernel X) (H j : ℕ) :
    loop μ G.approx (mixedWord K M R H j) =
      (Matrix.trace ((G.transfer μ K)^(H-1-j) * G.transfer μ M *
        (G.transfer μ K)^(j-1) * G.transfer μ R)).re := by
  rw [G.loop_eq μ _ (by simp [mixedWord])]
  simp [mixedWord, Matrix.mul_assoc]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_mixed (a : ι → ℝ) (M R : Matrix ι ι ℂ) (hr : R.IsHermitian) (H n : ℕ) :
    (Matrix.trace ((diag a)^(H-1-n) * M * (diag a)^(n-1) * R)).re =
      pair H a (fun i j => (M i j * star (R i j)).re) n := by
  simp only [diag, Matrix.diagonal_pow, Matrix.trace, Matrix.diag_apply, Complex.re_sum, pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.pow_apply, Pi.pow_apply,
    ← hr.apply j i, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem mixed_diag (a : ι → ℝ) (M R : Matrix ι ι ℂ) (hr : R.IsHermitian)
    {H : ℕ} (h : 4 ≤ H) :
    curvature (fun j => (Matrix.trace ((diag a)^(H-1-j) * M * (diag a)^(j-1) * R)).re) 1 =
      ∑ i, ∑ j, (M i j * star (R i j)).re * (a i ^ (H-4) * (a i-a j)^2) := by
  rw [funext (trace_mixed a M R hr H)]
  unfold curvature pair
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show H-1-1 = H-4+2 by omega, show H-1-(1+1) = H-4+1 by omega,
    show H-1-(1+2) = H-4 by omega, pow_add, pow_add]
  norm_num
  ring

end Count
