import MirrorUnitary

/-! Embed the gauge image in Euclidean space, centered at the identity
and scaled so that squared distance is one quarter of the link action. -/
noncomputable section
namespace Frost
open YangMills (GaugeGroup)
open scoped WilsonCut Matrix.Norms.Frobenius

abbrev Ambient (g : GaugeGroup) := EuclideanSpace ℂ (Fin (g.n+1) × Fin (g.n+1))

variable {g : GaugeGroup}

private def coords (v : g.image) : Ambient g := WithLp.toLp 2 fun ij => v.val.val ij.1 ij.2

private theorem coords_cont (g : GaugeGroup) : Continuous (coords (g:=g)) := by
  have hv : Continuous (fun v : g.image => v.val.val) := continuous_id.subtype_val.subtype_val
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij => ?_)
  exact (continuous_apply ij.2).comp ((continuous_apply ij.1).comp hv)

private theorem coords_sq (u v : g.image) :
    ‖coords v - coords u‖^2 = 2 * ((g.n+1:ℕ):ℝ) * Mirror.w (u⁻¹ * v) := by
  have tr (X : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) :
      (X * star X).trace.re = ∑ i, ∑ j, ‖X i j‖^2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply,
      Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have he : (v.val.val * star u.val.val).trace.re = (u.val.val * star v.val.val).trace.re := by
    rw [show v.val.val * star u.val.val = star (u.val.val * star v.val.val) by
      rw [star_mul, star_star]]
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
    simp
  have hn : 0 < ((g.n+1:ℕ):ℝ) := by positivity
  have un (x : g.image) : x.val.val * star x.val.val = 1 := x.val.property.2
  rw [norm_sub_rev, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  change (∑ i, ∑ j, ‖(u.val.val - v.val.val) i j‖^2) = _
  rw [← tr, star_sub, sub_mul, mul_sub, mul_sub, un u, un v, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Mirror.w_swap]
  have ht : Mirror.w (v*u⁻¹) =
      1 - (v.val.val * star u.val.val).trace.re / ((g.n+1:ℕ):ℝ) := rfl
  rw [ht]
  simp only [Complex.sub_re, Complex.natCast_re, he]
  field_simp
  ring

theorem embedding {β : ℝ} (hb : 0 ≤ β) (g : GaugeGroup) :
    ∃ f : g.image → Ambient g, Continuous f ∧ f 1 = 0 ∧
      ∀ u v, ‖f v - f u‖^2 = β/4 * Mirror.w (u⁻¹ * v) := by
  let r := Real.sqrt (β / (8 * ((g.n+1:ℕ):ℝ)))
  refine ⟨fun v => r • (coords v - coords 1),(continuous_const (y:=r)).smul
    ((coords_cont g).sub (continuous_const (y:=coords (1:g.image)))),by simp,?_⟩
  intro u v
  have hn : 0 < ((g.n+1:ℕ):ℝ) := by positivity
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    coords_sq]
  unfold r
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring

end Frost
