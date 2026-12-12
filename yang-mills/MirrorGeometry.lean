import MirrorBase

/-! The reflection plane at time h−2 sends the strip centered at 2h−2
to the one centered at 4h−2. After moving the plane to zero, each face
assigned to the first strip lies in the closed positive half. -/

noncomputable section
namespace Mirror
open YangMills (Axis GaugeGroup Directions timeAxis)
open Seam (firstCut secondCut)

variable {g : GaugeGroup} {l : Rect.Size} {h : ℕ} [NeZero h]

private lemma centers (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1) :
    Rect.center l 1 (firstCut h) + Rect.center l 1 (secondCut h) =
      offset l h + offset l h := by
  funext a
  by_cases ha : a = timeAxis
  · subst a
    simp only [Pi.add_apply, Rect.center, firstCut, secondCut, offset, Pi.single_eq_same]
    rw [← Nat.cast_add, ← Nat.cast_add,
      show 2*(h-1)*1 + 2*(2*h-1)*1 = (h-2)+(h-2)+(l timeAxis).val by omega,
      Nat.cast_add, ZMod.natCast_self, add_zero]
  simp [Rect.center, offset, ha]

private lemma site_swap (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1)
    (x : Rect.Site l) :
    Rect.timeMirror (x + Rect.center l 1 (firstCut h) + -offset l h) + offset l h =
      Rect.timeMirror x + Rect.center l 1 (secondCut h) := by
  funext a
  by_cases ha : a = timeAxis
  · subst a
    have he := congrFun (centers hh hl) timeAxis
    simp only [Pi.add_apply] at he
    simp only [Rect.timeMirror, Pi.add_apply, Pi.neg_apply, if_true]
    rw [show Rect.center l 1 (secondCut h) timeAxis =
      offset l h timeAxis + offset l h timeAxis - Rect.center l 1 (firstCut h) timeAxis
        from eq_sub_of_add_eq' he]
    abel
  simp [Rect.timeMirror, Rect.center, offset, ha]

private lemma view_swap (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1)
    (U : Rect.Configuration g l) :
    Rect.view 1 (firstCut h) (reflect h U) =
      Rect.timeMirrorLinks (Rect.view 1 (secondCut h) U) := by
  funext e
  obtain ⟨x,a⟩ := e
  have he := site_swap hh hl x
  by_cases ha : a = timeAxis
  · subst a
    simp only [Rect.view, reflect, shift, Rect.timeMirrorLinks, if_true]
    rw [sub_add_eq_add_sub, he, sub_add_eq_add_sub]
  simp only [Rect.view, reflect, shift, Rect.timeMirrorLinks, ha, if_false, he]

theorem bill_reflect (β : ℝ) (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1) :
    Seam.bill (g:=g) (l:=l) β (secondCut h) =
      Seam.bill β (firstCut h) ∘ reflect h := by
  funext U
  simp only [Function.comp_apply, Seam.bill, Seam.layer, view_swap hh hl,
    Rect.mirrorLinks_involutive g l _]
  rw [add_comm]

/-- An assigned face starts at the center or one lattice step away. -/
private lemma near_center (x : Rect.Site l) (a : Axis)
    (hp : 0 < Rect.weight 1 (x,a) + Rect.weight 1 (Rect.mirror (x,a))) :
    (x timeAxis).val ≤ 1 ∨ (l timeAxis).val - 1 ≤ (x timeAxis).val := by
  have aux (e : Rect.Site l × Axis) (h : 0 < Rect.weight 1 e) : Rect.active 1 e := by
    by_contra hn
    simp [Rect.weight, hn] at h
  by_cases hx : 0 < Rect.weight 1 (x,a)
  · have ha := aux _ hx
    simp only [Rect.active] at ha
    omega
  have hy := aux (Rect.mirror (x,a)) (by linarith)
  by_cases ha : a = timeAxis
  · subst a
    simp only [Rect.active, Rect.mirror, if_true, Pi.sub_apply, Rect.timeMirror,
      Pi.single_eq_same, Rect.shifted_val, ne_eq, not_true_eq_false, and_false, or_false] at hy
    omega
  by_cases hz : x timeAxis = 0
  · simp [hz]
  simp only [Rect.active, Rect.mirror, ha, if_false, Rect.timeMirror, if_true, ZMod.neg_val, hz] at hy
  omega

private lemma shifted_time (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1)
    (p : Seam.Face l) (hp : 0 < Seam.share 1 (firstCut h) p) :
    ((p.1 - offset l h) timeAxis).val < (l timeAxis).val / 2 := by
  let y := (p.1 - Rect.center l 1 (firstCut h)) timeAxis
  have ht : y.val ≤ 1 ∨ (l timeAxis).val - 1 ≤ y.val := near_center _ _ hp
  have he : (p.1 - offset l h) timeAxis = y + (h : ZMod (l timeAxis).val) := by
    simp only [y, Pi.sub_apply, Rect.center, firstCut, offset, Pi.single_eq_same]
    rw [show 2*(h-1)*1 = h-2+h by omega, Nat.cast_add]
    abel
  rw [he]
  have hm := ZMod.val_natCast_of_lt (show h < (l timeAxis).val by omega)
  have hy := y.val_lt
  by_cases hs : y.val + (h : ZMod (l timeAxis).val).val < (l timeAxis).val
  · rw [ZMod.val_add_of_lt hs]
    omega
  rw [ZMod.val_add_of_le (le_of_not_gt hs)]
  omega

private lemma on_side (hl : Even (l timeAxis).val) (U V : Rect.Configuration g l)
    (hu : agree U V) (x : Rect.Site l) (a : Directions)
    (hx : (x timeAxis).val < (l timeAxis).val / 2) :
    Rect.face U (x,a) = Rect.face V (x,a) := by
  have ha : a.val.1 ≠ timeAxis := (a.property.trans_le (Fin.le_last _)).ne
  have he (z : Rect.Site l) (b : Axis) (hz : (z timeAxis).val < (l timeAxis).val / 2) :
      U (z,b) = V (z,b) := by
    apply hu
    by_cases hb : b = timeAxis
    · subst b
      rw [Rect.neg_time_iff hl]
      exact hz.not_ge
    rw [Rect.neg_space_iff hl _ hb]
    exact hz.le.not_gt
  have h₁ := he x a.val.1 hx
  have h₂ := he (x + Pi.single a.val.1 1) a.val.2 (by simpa [Ne.symm ha] using hx)
  have h₃ : U (x + Pi.single a.val.2 1, a.val.1) = V (x + Pi.single a.val.2 1, a.val.1) := by
    apply hu
    rw [Rect.neg_space_iff hl _ ha]
    apply not_lt_of_ge
    by_cases hb : a.val.2 = timeAxis
    · rw [Pi.add_apply, hb, Pi.single_eq_same]
      have h1 : (1 : ZMod (l timeAxis).val).val ≤ 1 := by
        rw [ZMod.val_one_eq_one_mod]
        exact Nat.mod_le _ _
      rw [ZMod.val_add_of_lt (by omega)]
      omega
    simpa [Ne.symm hb] using hx.le
  simp only [Rect.face, Rect.plaquette, h₁, h₂, h₃, he x a.val.2 hx]

theorem local_observable (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1)
    (p : Seam.Face l) (hp : 0 < Seam.share 1 (firstCut h) p) :
    Local (side h) (Seam.observable (g:=g) p) := by
  intro U V huv
  have ev : Even (l timeAxis).val := ⟨2*h, by omega⟩
  have he := on_side ev (shift (offset l h) U) (shift (offset l h) V) huv
    (p.1 - offset l h) p.2 (shifted_time hh hl p hp)
  unfold shift at he
  rw [Rect.face_translate, Rect.face_translate, sub_add_cancel] at he
  exact he

theorem local_bill (β : ℝ) (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1) :
    Local (side h) (Seam.bill (g:=g) (l:=l) β (firstCut h)) := by
  intro U V huv
  unfold Seam.bill Seam.layer
  rw [Rect.translated, Rect.translated]
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p _ => ?_
  change Seam.share 1 (firstCut h) p * Seam.observable p U =
    Seam.share 1 (firstCut h) p * Seam.observable p V
  rcases (Seam.share_nonneg 1 (firstCut h) p).eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_mul]
  rw [local_observable hh hl p hp U V huv]

end Mirror
