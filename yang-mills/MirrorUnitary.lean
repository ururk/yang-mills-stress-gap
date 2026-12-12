import MirrorBase

/-! The Wilson trace cost is a squared matrix distance from the identity.
The trace of A* A gives the quadratic form and its parallelogram law. -/
noncomputable section
namespace Mirror
open YangMills (GaugeGroup)
open scoped ComplexOrder

def w {g : GaugeGroup} (v : g.image) : ℝ :=
  1 - v.val.val.trace.re / ((g.n+1 : ℕ) : ℝ)

variable {g : GaugeGroup}

theorem w_inv (v : g.image) : w v⁻¹ = w v := by
  change 1 - (star v.val.val).trace.re / ((g.n+1 : ℕ) : ℝ) = w v
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp [w]

theorem w_swap (v u : g.image) : w (v*u) = w (u*v) := by
  change 1 - (v.val.val * u.val.val).trace.re / ((g.n+1 : ℕ) : ℝ) = _
  rw [Matrix.trace_mul_comm]
  rfl

section
variable {ι : Type} [Fintype ι]

private def sizeSq (X : Matrix ι ι ℂ) := (star X * X).trace.re

private theorem nn (X : Matrix ι ι ℂ) : 0 ≤ sizeSq X :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).1

private theorem strict {X : Matrix ι ι ℂ} (hx : X ≠ 0) : 0 < sizeSq X := by
  apply lt_of_le_of_ne (nn X)
  intro hz
  apply hx
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply Complex.ext
  · exact hz.symm
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).2.symm

private theorem triangle (X Y : Matrix ι ι ℂ) :
    sizeSq (X + Y) ≤ 2 * sizeSq X + 2 * sizeSq Y := by
  have h := nn (X - Y)
  simp only [sizeSq, star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub,
    Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re] at h ⊢
  linarith only [h]

private theorem unitary_left [DecidableEq ι] (V : unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    sizeSq (V.val * X) = sizeSq X := by
  unfold sizeSq
  rw [star_mul, ← mul_assoc, mul_assoc (star X), Unitary.coe_star_mul_self, mul_one]

end

private theorem identity (v : g.image) :
    sizeSq (v.val.val - 1) = 2 * ((g.n+1 : ℕ) : ℝ) * w v := by
  have hn : ((g.n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold sizeSq w
  rw [star_sub, star_one, sub_mul, mul_sub, Unitary.coe_star_mul_self, mul_one, one_mul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose, Matrix.trace_one, Fintype.card_fin]
  simp only [Complex.sub_re, Complex.star_def, Complex.conj_re, Complex.natCast_re]
  field_simp
  ring

theorem w_nonneg (v : g.image) : 0 ≤ w v := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * ((g.n+1 : ℕ) : ℝ) by positivity)
  rw [← identity]
  exact nn _

theorem w_pos {v : g.image} (hv : v ≠ 1) : 0 < w v := by
  apply pos_of_mul_pos_right _ (show 0 ≤ 2 * ((g.n+1 : ℕ) : ℝ) by positivity)
  rw [← identity]
  apply strict
  exact sub_ne_zero.mpr fun h => hv (Subtype.ext (Subtype.ext h))

theorem w_mul (v u : g.image) : w (v*u) ≤ 2*w v + 2*w u := by
  have h := triangle (v.val.val - 1) (v.val.val * (u.val.val - 1))
  rw [unitary_left v.val] at h
  have he : v.val.val - 1 + v.val.val * (u.val.val - 1) = (v*u).val.val - 1 := by
    change _ = v.val.val * u.val.val - 1
    rw [mul_sub, mul_one]
    abel
  rw [he, identity, identity, identity] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * ((g.n+1 : ℕ) : ℝ) by positivity)
  linarith only [h]

end Mirror
