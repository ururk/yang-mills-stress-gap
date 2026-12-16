import CountChecks
import CountSplit
import CountGram

/-! Apply the spectral split to all the marks with a single set of indices.
The retained block of size |S|² uses at most 2|S|² real coordinates. -/
noncomputable section
namespace Count
open Thermal

variable {ι I : Type} [Fintype ι] [Fintype I]
    {H t n : ℕ} {q ε Q : ℝ}

def rows [DecidableEq ι] (a : ι → ℝ) (M : I → Matrix ι ι ℂ) (H : ℕ) (x y : I) (j : ℕ) :=
  (Matrix.trace ((diag a)^(H-1-j) * M x * (diag a)^(j-1) * M y)).re

theorem diagonal [DecidableEq ι] (a : ι → ℝ) (M : I → Matrix ι ι ℂ)
    (ha : ∀ i, 0 ≤ a i) (hm : ∀ x, (M x).IsHermitian)
    (hn : 1 ≤ n) (h : 2*(n+2) ≤ H)
    (hq : 0 < q) (hq' : q ≤ 1) (he : 0 < ε)
    (ht : Checks H t q ε Q (total a) (rows a M H)) :
    Comparison n q ε (total a H) (rows a M H)
      (fun x => (Matrix.trace ((diag a)^(H-4) * (M x)^4)).re) := by
  obtain ⟨S,hS,hs⟩ := Count.split a hn h ht.fits ha hq hq' he ht.pos ht.traces.le ht.tail
  let f (i j : ι) := factor H (a i) (a j)
  have hf (i j) : 0 ≤ f i j := mul_nonneg (pow_nonneg (ha i) _) (sq_nonneg _)
  let V (x) := ∑ i ∈ S, ∑ j ∈ S, weights (M x) i j * f i j
  have hsig : signal (rows a M H) = cross M f := by
    funext x y
    exact mixed_diag a (M x) (M y) (hm y) (by omega : 4 ≤ H)
  have hv : 2*(∑ x, V x) ≤ ε * size I * total a H := by
    have hu := ht.spread.le
    rw [hsig] at hu
    exact absorb (Nat.cast_nonneg _) (pow_pos hq _) (Nat.cast_nonneg _) he ht.pos
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      hS (gram S M f hf) hu
  apply collect (A:=fun x => rows a M H x x) _ hv
  intro x
  have hr : rows a M H x x = pair H a (weights (M x)) :=
    funext (trace_pair a (hm x) H)
  rw [hr]
  exact (hs _ (fun _ _ => sq_nonneg _) (weights_symm (hm x))).trans
    (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (cost_le a ha (hm x) H) _) he.le) _) _)

end Count
