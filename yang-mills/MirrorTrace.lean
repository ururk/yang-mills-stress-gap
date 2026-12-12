import ThermalConvex

/-! A two-insertion bound without a dimension factor. Symmetrization
in the transfer basis leaves an entry of the squared insertion. Its
spectral measure is a probability law, so scalar Young applies row by row. -/
noncomputable section
namespace Mirror
open Thermal
open scoped ComplexOrder

private theorem young (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((n:ℝ)+1) * x^n * y ≤ y^(n+1) + (n:ℝ) * x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := mul_nonneg (show 0 ≤ ((n:ℝ)+1) * x^n by positivity) (sq_nonneg (x-y))
    have ht := mul_le_mul_of_nonneg_right ih hy
    simp only [Nat.cast_succ, pow_succ] at ht ⊢
    nlinarith only [hs, ht]

private theorem scalar {h : ℕ} (hh : 2 ≤ h) (a b r : ℝ) :
    (h:ℝ) * r^2 * (b^2 * (a^(h-1))^2) ≤
      r^(2*h) * b^(2*h) + ((h:ℝ)-1) * a^(2*h) := by
  have he := young (h-1) (sq_nonneg a) (sq_nonneg (r*b))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h),
    Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one, sub_add_cancel,
    ← pow_mul a 2 (h-1), Nat.mul_comm 2 (h-1), pow_mul a,
    ← pow_mul (r*b), mul_pow r b 2, mul_pow r b (2*h), ← pow_mul a 2 h] at he
  nlinarith only [he]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Matrix ι ι ℂ}

private theorem row_spec (hj : J.IsHermitian) (i : ι) (n : ℕ) :
    ((J^n) i i).re = ∑ j, weights hj.eigenvectorUnitary.val i j * (hj.eigenvalues j)^n := by
  let D := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hj.eigenvectorUnitary
  have he : J = D (diag hj.eigenvalues) := hj.spectral_theorem
  have hn : J^n = D ((diag hj.eigenvalues)^n) :=
    (congrArg (· ^ n) he).trans (map_pow D _ n).symm
  conv_lhs =>
    rw [hn, Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag, Matrix.diagonal_pow, Matrix.mul_diagonal, Pi.pow_apply, Matrix.star_apply,
    mul_right_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

private theorem row_bound (hj : J.IsHermitian) (i : ι) {h : ℕ} (hh : 2 ≤ h) (a r : ℝ) :
    (h:ℝ) * r^2 * (((J^2) i i).re * (a^(h-1))^2) ≤
      r^(2*h) * ((J^(2*h)) i i).re + ((h:ℝ)-1) * a^(2*h) := by
  let w := weights hj.eigenvectorUnitary.val i
  have hw : ∑ j, w j = 1 := by
    simpa [w] using (row_spec hj i 0).symm
  rw [row_spec hj, row_spec hj]
  conv_rhs => rhs; rw [← one_mul (((h:ℝ)-1) * a^(2*h))]; lhs; rw [← hw]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have ht := mul_le_mul_of_nonneg_left (scalar hh a (hj.eigenvalues j) r)
    (show 0 ≤ w j from sq_nonneg _)
  unfold w at *
  linarith only [ht]

private theorem pair_bound (a : ι → ℝ) (hj : J.IsHermitian) (h : ℕ) :
    pair (2*h) a (weights J) h ≤ ∑ i, ((J^2) i i).re * (a i ^ (h-1))^2 := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  simp only [diag_square hj, Complex.ofReal_re]
  rw [← sum_symm (weights J) (weights_symm hj) (fun i => (a i ^ (h-1))^2)]
  simp only [pair, Finset.mul_sum, show 2*h-1-h = h-1 by omega]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a i^(h-1) - a j^(h-1))])
    (sq_nonneg _)

private theorem diag_bound (a : ι → ℝ) (hj : J.IsHermitian) {h : ℕ} (hh : 2 ≤ h) (r : ℝ) :
    (h:ℝ)*r^2*(Matrix.trace ((diag a)^(h-1)*J*((diag a)^(h-1)*J))).re ≤
      r^(2*h)*(Matrix.trace (J^(2*h))).re + ((h:ℝ)-1)*(Matrix.trace ((diag a)^(2*h))).re := by
  have hp := trace_pair a hj (2*h) h
  rw [show 2*h-1-h = h-1 by omega, Matrix.mul_assoc _ _ J] at hp
  rw [hp, trace_plain]
  refine (mul_le_mul_of_nonneg_left (pair_bound a hj h) (by positivity :
    0 ≤ (h:ℝ)*r^2)).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← pow_mul (a i) 2 h]
  exact row_bound hj i hh (a i) r

theorem trace_bound {K J : Matrix ι ι ℂ} (hk : K.PosSemidef) (hj : J.PosSemidef)
    {h : ℕ} (hh : 2 ≤ h) (r : ℝ) :
    (h:ℝ)*r^2*(Matrix.trace (K^(h-1)*J*(K^(h-1)*J))).re ≤
      r^(2*h)*(Matrix.trace (J^(2*h))).re + ((h:ℝ)-1)*(Matrix.trace (K^(2*h))).re := by
  let V := star hk.isHermitian.eigenvectorUnitary
  let D := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) V
  let a := hk.isHermitian.eigenvalues
  have hd : D K = diag a := hk.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hm : (D J).PosSemidef := hj.mul_mul_conjTranspose_same V.val
  have transport (X : Matrix ι ι ℂ) : Matrix.trace X = Matrix.trace (D X) := by
    unfold D
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  rw [transport, transport (J^(2*h)), transport (K^(2*h))]
  simp only [map_mul, map_pow, hd]
  exact diag_bound a hm.isHermitian hh r

end Mirror
