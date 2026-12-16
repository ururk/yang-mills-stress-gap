import CountDiagonal

/-! Diagonalize a single positive matrix for the full family of pairs.
The same unitary change of basis preserves every mixed trace. -/
noncomputable section
namespace Count
open Thermal
open scoped ComplexOrder
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]
    {H t n : ℕ} {q ε Q : ℝ}

theorem matrix_bound {K : Matrix ι ι ℂ} {M : I → Matrix ι ι ℂ}
    (hK : K.PosSemidef) (hM : ∀ x, (M x).IsHermitian)
    (hn : 1 ≤ n) (h : 2*(n+2) ≤ H)
    (hq : 0 < q) (hq' : q ≤ 1) (he : 0 < ε)
    (ht : Checks H t q ε Q (fun k => (Matrix.trace (K^k)).re)
      (fun x y j => (Matrix.trace (K^(H-1-j) * M x * K^(j-1) * M y)).re)) :
    Comparison n q ε (Matrix.trace (K^H)).re
      (fun x y j => (Matrix.trace (K^(H-1-j) * M x * K^(j-1) * M y)).re)
      (fun x => (Matrix.trace (K^(H-4) * (M x)^4)).re) := by
  let V := star hK.isHermitian.eigenvectorUnitary
  let D := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) V
  let a := hK.isHermitian.eigenvalues
  have ha : ∀ i, 0 ≤ a i := hK.eigenvalues_nonneg
  have diagK : D K = diag a := hK.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have herm (x) : (D (M x)).IsHermitian := by
    apply Matrix.isHermitian_iff_isSelfAdjoint.mpr
    show star (D (M x)) = D (M x)
    rw [← map_star, (hM x).star_eq]
  have transport (X : Matrix ι ι ℂ) : Matrix.trace X = Matrix.trace (D X) := by
    unfold D
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have plain (j : ℕ) : (Matrix.trace (K^j)).re = total a j := by
    rw [transport, map_pow,diagK]
    simpa only [mul_one,pow_one,total] using trace_plain a j 1
  have mixed (x y : I) (j : ℕ) :
      (Matrix.trace (K^(H-1-j) * M x * K^(j-1) * M y)).re =
        rows a (fun x => D (M x)) H x y j := by
    rw [transport]
    simp only [map_mul,map_pow,diagK,rows]
  have fourth (x : I) : (Matrix.trace (K^(H-4) * (M x)^4)).re =
      (Matrix.trace ((diag a)^(H-4) * (D (M x))^4)).re := by
    rw [transport,map_mul,map_pow,map_pow,diagK]
  simp only [plain,mixed,fourth] at ht ⊢
  exact diagonal a _ ha herm hn h hq hq' he ht

end Count
