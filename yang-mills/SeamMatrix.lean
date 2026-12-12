import ThermalConvex

/-! A positive insertion defines nonnegative diagonal weights in an
eigenbasis of the unmarked transfer matrix. Four copies of its length
comparison are controlled by one unmarked trace. -/

namespace Seam
open scoped ComplexOrder

private lemma weighted {ι : Type} [Fintype ι] (a w : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i) (h : ℕ) (hh : 0 < h) :
    (∑ i, (a i)^(2*h-1) * w i)^4 ≤
      (∑ i, (a i)^(h-1) * w i)^4 * ∑ i, ((a i)^h)^4 := by
  cases isEmpty_or_nonempty ι with
  | inl => simp
  | inr hi =>
    obtain ⟨j, hj, hm⟩ := Finset.exists_max_image Finset.univ
      (fun i => (a i)^h) Finset.univ_nonempty
    have hu : (∑ i, (a i)^(2*h-1) * w i) ≤
        (∑ i, (a i)^(h-1) * w i) * (a j)^h := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi' => ?_
      rw [show 2*h-1 = (h-1)+h by omega, pow_add, mul_right_comm]
      exact mul_le_mul_of_nonneg_left (hm i hi')
        (mul_nonneg (pow_nonneg (ha i) _) (hw i))
    have hp := pow_le_pow_left₀
      (Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (ha i) _) (hw i)) hu 4
    rw [mul_pow] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => ((a i)^h)^4)
        (fun i _ => pow_nonneg (pow_nonneg (ha i) _) _) hj) (by positivity))

theorem matrix {ι : Type} [Fintype ι] [DecidableEq ι] {K J : Matrix ι ι ℂ}
    (hK : K.PosSemidef) (hJ : J.PosSemidef) (h : ℕ) (hh : 0 < h) :
    (Matrix.trace (K^(2*h-1)*J)).re ^ 4 ≤
      (Matrix.trace (K^(h-1)*J)).re ^ 4 * (Matrix.trace (K^(2*(2*h)))).re := by
  let V := star hK.isHermitian.eigenvectorUnitary
  let D := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) V
  let a := hK.isHermitian.eigenvalues
  have ha : ∀ i, 0 ≤ a i := hK.eigenvalues_nonneg
  have diagK : D K = Thermal.diag a := hK.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have pos : (D J).PosSemidef := hJ.mul_mul_conjTranspose_same V.val
  let w (i : ι) := (D J i i).re
  have hw (i : ι) : 0 ≤ w i := (Complex.nonneg_iff.mp (pos.diag_nonneg (i := i))).1
  have transport (X : Matrix ι ι ℂ) : Matrix.trace X = Matrix.trace (D X) := by
    unfold D
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have marked (k : ℕ) : (Matrix.trace (K^k * J)).re = ∑ i, (a i)^k * w i := by
    rw [transport, map_mul, map_pow, diagK]
    simp only [Thermal.diag, Matrix.diagonal_pow, Matrix.trace, Matrix.diag_apply,
      Complex.re_sum, Matrix.diagonal_mul, Pi.pow_apply, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, w]
  have plain : (Matrix.trace (K^(2*(2*h)))).re = ∑ i, ((a i)^h)^4 := by
    rw [show 2*(2*h) = h*4 by omega, transport, map_pow, diagK, Thermal.trace_plain]
  rw [marked, marked, plain]
  exact weighted a w ha hw h hh

end Seam
