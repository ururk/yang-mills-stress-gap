import Mathlib
import ThermalData

/-!
Trace identities for Hermitian insertions in a diagonal transfer basis.
The fourth moment dominates the sum of squared row masses because it
includes all squared matrix elements of the square of the insertion.
-/
noncomputable section
namespace Thermal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def diag (a : ι → ℝ) := Matrix.diagonal (fun i => (a i : ℂ))

def weights (M : Matrix ι ι ℂ) (i j : ι) : ℝ := ‖M i j‖^2

omit [Fintype ι] [DecidableEq ι] in
theorem weights_symm {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (i j : ι) :
    weights M i j = weights M j i := by
  rw [weights, weights, ← hM.apply i j, norm_star]

omit [Fintype ι] [DecidableEq ι] in
private lemma entry {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (i j : ι) :
    M i j * M j i = (weights M i j : ℂ) := by
  rw [← hM.apply j i, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

theorem diag_square {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (i : ι) :
    (M^2) i i = ((∑ j, weights M i j : ℝ) : ℂ) := by
  rw [sq, Matrix.mul_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ => entry hM i j

theorem trace_pair (a : ι → ℝ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (H n : ℕ) :
    (Matrix.trace ((diag a)^(H-1-n) * M * (diag a)^(n-1) * M)).re =
      pair H a (weights M) n := by
  simp only [diag, Matrix.diagonal_pow, Matrix.trace, Matrix.diag_apply, Complex.re_sum, pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.pow_apply, Pi.pow_apply]
  have term (x y : ℝ) (p q : ℕ) :
      (x : ℂ)^p * M i j * (y : ℂ)^q * M j i =
        ((weights M i j * (x^p * y^q) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
      ← entry hM i j]
    ring
  rw [term, Complex.ofReal_re]

theorem cost_le (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (H : ℕ) :
    cost H a (weights M) ≤ (Matrix.trace ((diag a)^(H-4) * M^4)).re := by
  simp only [cost, diag, Matrix.diagonal_pow, Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.diagonal_mul, Pi.pow_apply, show M^4 = (M^2)^2 by rw [← pow_mul],
    diag_square (hM.pow 2), ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
    mul_comm (a i ^ (H-4))]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (ha i) _)
  have single : weights (M^2) i i ≤ ∑ j, weights (M^2) i j :=
    Finset.single_le_sum (f := fun j => weights (M^2) i j)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simpa only [weights, diag_square hM, Complex.norm_real, Real.norm_eq_abs, sq_abs] using single

theorem trace_plain (a : ι → ℝ) (H k : ℕ) :
    (Matrix.trace ((diag a)^(H*k))).re = ∑ i, ((a i)^H)^k := by
  simp only [diag, Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.re_sum,
    Pi.pow_apply, ← Complex.ofReal_pow, Complex.ofReal_re, pow_mul]

end Thermal
