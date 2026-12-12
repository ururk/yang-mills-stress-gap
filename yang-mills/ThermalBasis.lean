import ThermalMatrix
import ThermalBound

/-!
Reduction of finite transfer traces to the estimate for scalar spectral data.
A single unitary change of basis diagonalizes the empty strip. It preserves the
Hermitian insertion and the traces of all products in the bound.
-/

noncomputable section
namespace Thermal
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_bound {K M : Matrix ι ι ℂ} (hK : K.PosSemidef) (hM : M.IsHermitian)
    {H n : ℕ} (hn : 1 ≤ n) (h : 2*(n+2) ≤ H) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hz : 0 < (Matrix.trace (K^H)).re) (hy : 0 < (Matrix.trace (K^(H*2))).re)
    (ht : (Matrix.trace (K^H)).re * (Matrix.trace (K^(H*3))).re ≤
      (1+(q^H)^4)*(Matrix.trace (K^(H*2))).re^2) :
    curvature (fun j => (Matrix.trace (K^(H-1-j) * M * K^(j-1) * M)).re) n ≤
      2 * q^(n-1) * (Matrix.trace (K^(H-1-1) * M * K^(1-1:ℕ) * M)).re +
        q^H * ((Matrix.trace (K^(H-4) * M^4)).re + (Matrix.trace (K^H)).re) := by
  let V := star hK.isHermitian.eigenvectorUnitary
  let D := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) V
  let a := hK.isHermitian.eigenvalues
  have ha : ∀ i, 0 ≤ a i := hK.eigenvalues_nonneg
  have diagK : D K = diag a := hK.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have herm : (D M).IsHermitian := by
    apply Matrix.isHermitian_iff_isSelfAdjoint.mpr
    show star (D M) = D M
    rw [← map_star, hM.star_eq]
  have transport (X : Matrix ι ι ℂ) : Matrix.trace X = Matrix.trace (D X) := by
    unfold D
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have plain (k : ℕ) :
      (∑ i, ((a i)^H)^k) = (Matrix.trace (K^(H*k))).re := by
    rw [transport, map_pow, diagK, trace_plain]
  have eZ : ∑ i, (a i)^H = (Matrix.trace (K^H)).re := by simpa using plain 1
  have marked (j : ℕ) :
      (Matrix.trace (K^(H-1-j) * M * K^(j-1) * M)).re = pair H a (weights (D M)) j := by
    rw [transport]
    simp only [map_mul, map_pow, diagK, trace_pair a herm]
  have fourth : cost H a (weights (D M)) ≤ (Matrix.trace (K^(H-4) * M^4)).re := by
    rw [transport, map_mul, map_pow, map_pow, diagK]
    exact cost_le a ha herm H
  rw [funext marked, marked 1]
  exact (estimate a (weights (D M)) hn h ha (fun _ _ => sq_nonneg _)
    (weights_symm herm) hq hq' hz hy eZ (plain 2) (plain 3) ht).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left fourth _) (pow_pos hq H).le) _)

end Thermal
