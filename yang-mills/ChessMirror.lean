import ChessBase

/-! Time reflection reverses a unit cell. Its action on the corner sum
is the permutation that flips the time bit. For temporal plaquettes
this bit has no effect on the offset. -/
noncomputable section
namespace Chess
open Rect
open YangMills (Axis timeAxis GaugeGroup Directions)
open scoped Classical WilsonCut Matrix.Norms.Frobenius

variable {l : Rect.Size} {g : GaugeGroup}

-- The plaquette identities below are adapted from RectAction.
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

private lemma active_space (d : ℕ) (x : Site l) {a : Axis} (ha : a ≠ timeAxis)
    (hx : (x timeAxis).val ≤ d) : active d (x,a) :=
  hx.lt_or_eq.imp id (fun h => ⟨h,ha⟩)

private lemma face_equal (d : ℕ) (hd : d < (l timeAxis).val) (U V : Configuration g l)
    (he : ∀ e, active d e → U e = V e) (x : Site l) {a b : Axis}
    (hab : a < b) (hx : active d (x,b)) : plaquette U x a b = plaquette V x a b := by
  have ha := lower_axis hab
  have ht : (x timeAxis).val ≤ d := hx.elim le_of_lt (fun h => h.1.le)
  have h₁ := he (x,a) (active_space _ _ ha ht)
  have h₂ := he (x + Pi.single a 1,b) (by simpa [active, Ne.symm ha] using hx)
  have hu : ((x + Pi.single b 1 : Site l) timeAxis).val ≤ d := by
    by_cases hb : b = timeAxis
    · subst b
      have hk : (x timeAxis).val < d := by simpa [active] using hx
      have h1 : (1 : ZMod (l timeAxis).val).val ≤ 1 := by
        rw [ZMod.val_one_eq_one_mod]
        exact Nat.mod_le _ _
      have hsum : (x timeAxis).val + (1 : ZMod (l timeAxis).val).val ≤ d := by omega
      rw [Pi.add_apply, Pi.single_eq_same, ZMod.val_add_of_lt (hsum.trans_lt hd)]
      exact hsum
    · simpa [Ne.symm hb] using ht
  have h₃ := he (x + Pi.single b 1,a) (active_space _ _ ha hu)
  rw [plaquette, plaquette, h₁, h₂, h₃, he _ hx]

private def flipTime (b : Bits) : Bits := fun a => if a = timeAxis then !(b a) else b a

private theorem flipTime_twice : Function.Involutive flipTime := by
  intro b
  funext a
  by_cases ha : a = timeAxis <;> simp [flipTime,ha]

private theorem corner_mirror (x : Site l) (d : Directions) (b : Bits) :
    (mirror (x + corner l d b,d.val.2)).1 =
      reverse timeAxis x + corner l d (flipTime b) := by
  have ha := (lower_axis d.property).symm
  funext a
  by_cases ht : a = timeAxis
  · subst a
    by_cases hd : d.val.2 = timeAxis
    · simp [mirror,timeMirror,reverse,corner,hd]
      have hs : ∀ j : Axis, j = timeAxis → (Pi.single j 1 : Site l) timeAxis = 1 := by
        rintro _ rfl
        exact Pi.single_eq_same _ _
      exact hs _ hd
    cases hb : b timeAxis <;>
      simp [mirror,timeMirror,reverse,corner,flipTime,ha,hd,Ne.symm hd,hb]
    abel
  by_cases hd : d.val.2 = timeAxis <;>
    simp [mirror,timeMirror,reverse,corner,flipTime,ht,hd]

theorem cell_mirror (x : Rect.Site l) (U : Rect.Configuration g l) :
    cell x (Rect.timeMirrorLinks U) = cell (reverse timeAxis x) U := by
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Fintype.sum_bijective flipTime flipTime_twice.bijective _ _ fun b => ?_
  change 1 - reTr (plaquette (timeMirrorLinks U) (x + corner l d b) d.val.1 d.val.2) /
    ((g.n+1 : ℕ) : ℝ) = _
  rw [trace_reflect U _ d.property,corner_mirror]
  rfl

private theorem corner_active (x : Site l) (hx : side timeAxis x)
    (d : Directions) (b : Bits) :
    active ((l timeAxis).val / 2) (x + corner l d b,d.val.2) := by
  unfold side at hx
  by_cases hd : d.val.2 = timeAxis
  · left
    simp [corner,hd,hx]
  apply active_space _ _ hd
  rw [Pi.add_apply]
  have h1 : ((corner l d b) timeAxis).val ≤ 1 := by
    unfold corner
    split_ifs
    · simp
    · rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
    · simp
  exact (ZMod.val_add_le _ _).trans (by omega)

theorem cell_local (hl : Even (l timeAxis).val) (x : Rect.Site l) (hx : side timeAxis x) :
    Mirror.Local Mirror.agree (cell (g:=g) x) := by
  intro U V he
  have hd : (l timeAxis).val / 2 < (l timeAxis).val :=
    Nat.div_lt_self (l timeAxis).property (by decide)
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
  unfold Seam.observable face
  rw [face_equal _ hd U V (fun e h => he e ((Mirror.active_iff hl e).mp h))
    _ d.property (corner_active x hx d b)]

end Chess
