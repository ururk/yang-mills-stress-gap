import CutWindow

/-! A two-unit time strip, in an eigenbasis of the positive empty transfer
matrix. The squared matrix elements of a single marked strip form the
symmetric weights. All traces in this file are unnormalized. -/
noncomputable section
namespace Thermal

variable {ι : Type*} [Fintype ι]

def pair (H : ℕ) (a : ι → ℝ) (w : ι → ι → ℝ) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, w i j * (a i ^ (H-1-n) * a j ^ (n-1))

def cost (H : ℕ) (a : ι → ℝ) (w : ι → ι → ℝ) : ℝ :=
  ∑ i, (∑ j, w i j)^2 * a i ^ (H-4)

/-- In this section the index counts two-unit strips. -/
def curvature (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  (A n - A (n+1)) - (A (n+1) - A (n+2))

theorem curvature_pair (a : ι → ℝ) (w : ι → ι → ℝ) {H n : ℕ}
    (hn : 1 ≤ n) (h : 2*(n+2) ≤ H) :
    curvature (pair H a w) n =
      ∑ i, ∑ j, w i j * (a i ^ (H-n-3) * a j ^ (n-1) * (a i-a j)^2) := by
  unfold curvature pair
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show H-1-n = H-n-3+2 by omega, show H-1-(n+1) = H-n-3+1 by omega,
    show H-1-(n+2) = H-n-3 by omega, show n+1-1 = n-1+1 by omega,
    show n+2-1 = n-1+2 by omega, pow_add, pow_add, pow_add, pow_add]
  ring

theorem sum_symm (w : ι → ι → ℝ) (hs : ∀ i j, w i j = w j i) (f : ι → ℝ) :
    (∑ i, ∑ j, w i j * (f i + f j)) = 2 * ∑ i, (∑ j, w i j) * f i := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  rw [two_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]

theorem initial (H : ℕ) (a : ι → ℝ) (w : ι → ι → ℝ) :
    pair H a w 1 = ∑ i, (∑ j, w i j) * a i ^ (H-2) := by
  simp only [pair, show H-1-1 = H-2 by omega, Nat.sub_self, pow_zero, mul_one,
    Finset.sum_mul]

end Thermal
