import MirrorMove

/-! Separate translates of a small Wilson trace neighborhood by spacing
the trace cost of their centers along a nonconstant group path. -/
noncomputable section
namespace Bond
open YangMills (GaugeGroup)

private theorem trace_bound {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) :
    X.trace.re ^ 2 ≤ (Fintype.card ι : ℝ) * (X * star X).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  have h := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => (X i i).re)
  rw [Finset.card_univ] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _))
  simp only [Matrix.mul_apply, Complex.re_sum, Matrix.star_apply, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact (sq_le_sq.mpr ((Complex.abs_re_le_norm (X i i)).trans (le_abs_self _))).trans
    (Finset.single_le_sum (f:=fun j => ‖X i j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

variable {g : GaugeGroup}

private theorem dist_sq (u v : g.image) :
    ((u.val.val - v.val.val) * star (u.val.val - v.val.val)).trace.re =
      2 * ((g.n+1:ℕ):ℝ) * Mirror.w (u*v⁻¹) := by
  have he : (v.val.val * star u.val.val).trace.re = (u.val.val * star v.val.val).trace.re := by
    rw [show v.val.val * star u.val.val = star (u.val.val * star v.val.val) by
      rw [star_mul, star_star]]
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
    simp
  have hn : 0 < ((g.n+1:ℕ):ℝ) := by positivity
  have un (x : g.image) : x.val.val * star x.val.val = 1 := x.val.property.2
  rw [star_sub, sub_mul, mul_sub, mul_sub, un u, un v, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_one, Fintype.card_fin]
  simp only [Complex.sub_re, Complex.natCast_re, he]
  have ht : Mirror.w (u*v⁻¹) =
      1 - (u.val.val * star v.val.val).trace.re / ((g.n+1:ℕ):ℝ) := rfl
  rw [ht]
  field_simp
  ring

theorem difference (u v : g.image) :
    (Mirror.w u - Mirror.w v)^2 ≤ 2 * Mirror.w (u * v⁻¹) := by
  have hn : 0 < ((g.n+1:ℕ):ℝ) := by positivity
  have h := trace_bound (u.val.val - v.val.val)
  rw [dist_sq, Matrix.trace_sub, Complex.sub_re, Fintype.card_fin] at h
  have he : Mirror.w u - Mirror.w v =
      -(u.val.val.trace.re - v.val.val.trace.re) / ((g.n+1:ℕ):ℝ) := by
    unfold Mirror.w
    ring
  rw [he, div_pow, neg_sq, div_le_iff₀ (sq_pos_of_pos hn)]
  exact h.trans_eq (by ring)

theorem packing (hg : g.IsSimple) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ+, ∃ y : Fin n.val → g.image, ∀ v : g.image, ∀ j k,
      Mirror.w (y j * v) < c / (n.val:ℝ)^2 →
      Mirror.w (y k * v) < c / (n.val:ℝ)^2 → j = k := by
  obtain ⟨a,ha,hs⟩ := Mirror.small_move hg
  refine ⟨a^2/8,by positivity,?_⟩
  intro n
  have hn : 0 < (n.val:ℝ) := Nat.cast_pos.mpr n.property
  let d := a / (n.val:ℝ)
  have hd : 0 < d := div_pos ha hn
  have hh (j : Fin n.val) : d * (j.val:ℝ) ∈ Set.Icc 0 a := by
    refine ⟨by positivity,?_⟩
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr j.isLt.le) hd.le).trans_eq
      (div_mul_cancel₀ a hn.ne')
  choose y hy using fun j => hs _ (hh j)
  refine ⟨y,?_⟩
  intro v
  have near (j : Fin n.val) (hj : Mirror.w (y j * v) < a^2/8/(n.val:ℝ)^2) :
      -(d/2) < d * (j.val:ℝ) - Mirror.w v ∧ d * (j.val:ℝ) - Mirror.w v < d/2 := by
    have h := difference (y j) v⁻¹
    rw [inv_inv,Mirror.w_inv,hy] at h
    have ht : (d * (j.val:ℝ) - Mirror.w v)^2 < (d/2)^2 :=
      (h.trans_lt (mul_lt_mul_of_pos_left hj (by norm_num : (0:ℝ) < 2))).trans_eq
        (by unfold d; ring)
    exact abs_lt.mp ((sq_lt_sq.mp ht).trans_eq (abs_of_pos (by positivity)))
  have sep (j k : Fin n.val) (hjk : j < k) :
      d * (j.val:ℝ) + d ≤ d * (k.val:ℝ) := by
    have he : (j.val:ℝ) + 1 ≤ (k.val:ℝ) := by exact_mod_cast (show j.val + 1 ≤ k.val from hjk)
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_left he hd.le
  intro j k hj hk
  rcases lt_trichotomy j k with h|h|h
  · linarith only [sep j k h,(near j hj).1,(near k hk).2]
  · exact h
  · linarith only [sep k j h,(near k hk).1,(near j hj).2]

end Bond
