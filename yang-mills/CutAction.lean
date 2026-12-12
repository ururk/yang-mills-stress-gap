import CutGeometry

/-! A continuous half of the Wilson energy on an even periodic lattice.
The larger axis of a face is temporal exactly when the face contains time.
Its edge determines the side of the face. Spatial faces in the two fixed
slices have weight one half in each copy of the action. -/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson
open scoped Classical Matrix.Norms.Frobenius

variable {l : ℕ+} {g : GaugeGroup}

private lemma space_shift (x : Site l) {a : Axis} (ha : a ≠ timeAxis) :
    timeMirror (x + Pi.single a 1) = timeMirror x + Pi.single a 1 := by
  funext b
  by_cases hb : b = timeAxis
  · simp [timeMirror, hb, Ne.symm ha]
  · simp [timeMirror, hb]

private lemma lower_axis {a b : Axis} (h : a < b) : a ≠ timeAxis :=
  (h.trans_le (Fin.le_last b)).ne

private def reTr (u : g.image) : ℝ := u.val.val.trace.re

private lemma trace_comm (u v : g.image) : reTr (u * v) = reTr (v * u) := by
  change (u.val.val * v.val.val).trace.re = (v.val.val * u.val.val).trace.re
  rw [Matrix.trace_mul_comm]

private lemma trace_inv (u : g.image) : reTr u⁻¹ = reTr u := by
  change (star u.val.val).trace.re = u.val.val.trace.re
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp

private lemma reverse_face (a b c d : g.image) :
    reTr (c * (b⁻¹ * (a⁻¹ * d))) = reTr (a * (b * (c⁻¹ * d⁻¹))) := by
  rw [← trace_inv (a * (b * (c⁻¹ * d⁻¹))),
    show (a * (b * (c⁻¹ * d⁻¹)))⁻¹ = d * (c * (b⁻¹ * a⁻¹)) by group,
    trace_comm d]
  simp only [mul_assoc]

private lemma trace_reflect (U : Configuration g l) (x : Site l) {a b : Axis}
    (hab : a < b) :
    reTr (plaquette (timeMirrorLinks U) x a b) =
      reTr (plaquette U (mirror (x,b)).1 a b) := by
  have ha := lower_axis hab
  by_cases hb : b = timeAxis
  · subst b
    let y := timeMirror x - Pi.single timeAxis 1
    have h1 : timeMirror x = y + Pi.single timeAxis 1 := (sub_add_cancel _ _).symm
    have h2 : timeMirror (x + Pi.single a 1) - Pi.single timeAxis 1 = y + Pi.single a 1 := by
      rw [space_shift x ha]
      unfold y
      abel
    have h3 : timeMirror (x + Pi.single timeAxis 1) = y := by
      funext i
      by_cases hi : i = timeAxis
      · simp [timeMirror, y, hi, sub_eq_add_neg, add_comm]
      · simp [timeMirror, y, hi]
    simp only [plaquette, timeMirrorLinks, mirror, ha, if_false, if_true, h2, h3, inv_inv]
    change reTr (U (timeMirror x,a) * ((U (y + Pi.single a 1,timeAxis))⁻¹ *
      ((U (y,a))⁻¹ * U (y,timeAxis)))) = reTr (plaquette U y a timeAxis)
    rw [h1]
    exact reverse_face _ _ _ _
  · simp [plaquette, timeMirrorLinks, mirror, ha, hb, space_shift x ha, space_shift x hb]

private abbrev Face (l : ℕ+) := Site l × Directions

private def edge (p : Face l) : Site l × Axis := (p.1, p.2.val.2)

private def reflect (p : Face l) : Face l := ((mirror (edge p)).1, p.2)

private lemma edge_reflect (p : Face l) : edge (reflect p) = mirror (edge p) := rfl

private lemma reflect_twice (l : ℕ+) : Function.Involutive (reflect (l := l)) := by
  intro p
  have he := congrArg Prod.fst (mirror_involutive l (edge p))
  exact Prod.ext he rfl

private def weight (p : Face l) : ℝ :=
  if pos (mirror (edge p)) then 0 else if pos (edge p) then 1 else 1/2

private lemma weight_add (hl : Even l.val) (p : Face l) :
    weight p + weight (reflect p) = 1 := by
  simp only [weight, edge_reflect, mirror_involutive l (edge p)]
  by_cases hp : pos (edge p)
  · simp [hp, disjoint hl _ hp]
  · by_cases hm : pos (mirror (edge p)) <;> norm_num [hp, hm]

private lemma face_equal (hl : Even l.val) (U V : Configuration g l)
    (h : ∀ e, ¬ pos (mirror e) → U e = V e) (x : Site l) {a b : Axis}
    (hab : a < b) (hx : ¬ pos (mirror (x,b))) :
    plaquette U x a b = plaquette V x a b := by
  have ha := lower_axis hab
  have he : (x + Pi.single a 1 : Site l) timeAxis = x timeAxis := by simp [Ne.symm ha]
  have h2 : ¬ pos (mirror (x + Pi.single a 1, b)) := by
    by_cases hb : b = timeAxis
    · subst b
      rw [neg_time_iff hl, he, ← neg_time_iff hl]
      exact hx
    · rw [neg_space_iff hl _ hb, he, ← neg_space_iff hl _ hb]
      exact hx
  have ht : (x timeAxis).val ≤ l.val/2 ∧ ((x + Pi.single b 1 : Site l) timeAxis).val ≤ l.val/2 := by
    by_cases hb : b = timeAxis
    · subst b
      rw [neg_time_iff hl] at hx
      refine ⟨(lt_of_not_ge hx).le, ?_⟩
      rw [Pi.add_apply, Pi.single_eq_same]
      apply (ZMod.val_add_le _ _).trans
      rw [ZMod.val_one_eq_one_mod]
      exact (Nat.add_le_add_left (Nat.mod_le _ _) _).trans (lt_of_not_ge hx)
    · rw [neg_space_iff hl _ hb] at hx
      simpa [Ne.symm hb] using le_of_not_gt hx
  have h1 := h (x,a) (by rw [neg_space_iff hl _ ha]; exact not_lt_of_ge ht.1)
  have h3 := h (x + Pi.single b 1,a) (by rw [neg_space_iff hl _ ha]; exact not_lt_of_ge ht.2)
  rw [plaquette, plaquette, h1, h _ h2, h3, h _ hx]

private def energy (U : Configuration g l) (p : Face l) : ℝ :=
  1 - reTr (plaquette U p.1 p.2.val.1 p.2.val.2) / ((g.n+1 : ℕ) : ℝ)

private def half (U : Configuration g l) : ℝ := ∑ p : Face l, weight p * energy U p

private lemma half_continuous (g : GaugeGroup) (l : ℕ+) :
    Continuous (half (g := g) (l := l)) := by
  apply continuous_finsetSum
  intro p _
  have hp : Continuous (fun U : Configuration g l => plaquette U p.1 p.2.val.1 p.2.val.2) := by
    unfold plaquette
    fun_prop
  have ht := hp.subtype_val.subtype_val.matrix_trace
  exact continuous_const.mul (continuous_const.sub ((Complex.continuous_re.comp ht).div_const _))

theorem split_energy (g : GaugeGroup) {l : ℕ+} (hl : Even l.val) :
    ∃ H : Configuration g l → ℝ, Continuous H ∧
      (∀ U V, (∀ e, ¬ pos (mirror e) → U e = V e) → H U = H V) ∧
      ∀ U, wilsonEnergy U = H U + H (timeMirrorLinks U) := by
  refine ⟨half, half_continuous g l, ?_, ?_⟩
  · intro U V h
    apply Finset.sum_congr rfl
    intro p _
    by_cases hx : pos (mirror (edge p))
    · simp [weight, hx]
    · unfold energy
      rw [face_equal hl U V h p.1 p.2.property hx]
  · intro U
    have he : half (timeMirrorLinks U) = ∑ p : Face l, weight (reflect p) * energy U p := by
      refine Fintype.sum_bijective reflect (reflect_twice l).bijective _ _ (fun p => ?_)
      rw [reflect_twice l p]
      unfold energy
      rw [trace_reflect U p.1 p.2.property]
      rfl
    rw [he]
    change (∑ p : Face l, energy U p) = (∑ p : Face l, weight p * energy U p) + _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [← add_mul, weight_add hl, one_mul]

end WilsonCut
