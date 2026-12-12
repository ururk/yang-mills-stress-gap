import MirrorLinks
import MirrorUnitary

/-! A change to a single time link is detected by one incident face.
Conversely the entire incident energy changes by a controlled amount. -/
noncomputable section
namespace Mirror
open YangMills (GaugeGroup Axis timeAxis)
open Seam (Face observable)

variable {g : GaugeGroup} {l : Rect.Size}

private theorem shifted_ne (hl : ∀ a, 2 ≤ (l a).val) (x : Rect.Site l) (a : Axis) :
    x + Pi.single a 1 ≠ x := by
  intro he
  have h := congrFun he a
  rw [Pi.add_apply, Pi.single_eq_same] at h
  have hz := add_left_cancel (h.trans (add_zero _).symm)
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (hl a), ZMod.val_zero] at hv
  contradiction

private theorem at_link (hl : ∀ a, 2 ≤ (l a).val) (x : Rect.Site l) (v : g.image)
    (U : Rect.Configuration g l) {a : Axis} (ha : a ≠ timeAxis) :
    Rect.plaquette (move x v U) x a timeAxis = Rect.plaquette U x a timeAxis * v⁻¹ := by
  simp [Rect.plaquette, move, ha, shifted_ne hl x a, mul_assoc]

private theorem insert_bound (L R v : g.image) :
    w (L * (v * R)) ≤ 2 * w (L * R) + 2 * w v := by
  rw [w_swap L (v * R), mul_assoc, w_swap L R, add_comm (2 * w (R * L)) (2 * w v)]
  exact w_mul v _

private theorem one_change (hl : ∀ a, 2 ≤ (l a).val) (x : Rect.Site l) (v : g.image)
    (U : Rect.Configuration g l) (p : Face l) (ht : touches x p) :
    observable p (move x v U) ≤ 2 * observable p U + 2 * w v := by
  obtain ⟨y,⟨⟨a,b⟩,hab⟩⟩ := p
  have ha : a ≠ timeAxis := (hab.trans_le (Fin.le_last _)).ne
  change w (Rect.plaquette (move x v U) y a b) ≤
    2 * w (Rect.plaquette U y a b) + 2 * w v
  change b = timeAxis ∧ (y = x ∨ y + Pi.single a 1 = x) at ht
  rcases ht with ⟨rfl, rfl|hx⟩
  · rw [at_link hl _ _ _ ha]
    simpa only [w_inv] using w_mul (Rect.plaquette U y a timeAxis) v⁻¹
  · subst x
    have hy := Ne.symm (shifted_ne hl y a)
    simp only [Rect.plaquette, move, Prod.mk.injEq, ha, hy, and_false, false_and,
      and_self, if_true, if_false, mul_assoc]
    exact insert_bound _ _ _

theorem move_upper (hl : ∀ a, 2 ≤ (l a).val) (x : Rect.Site l) (v : g.image)
    (U : Rect.Configuration g l) :
    localCost x (move x v U) ≤ 2 * localCost x U + 24 * w v := by
  have ht := touch_bound x (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (w_nonneg v))
  rw [show 12 * (2 * w v) = 24 * w v by ring] at ht
  refine le_trans ?_ (add_le_add le_rfl ht)
  unfold localCost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : touches x p
  · rw [if_pos hp, if_pos hp, if_pos hp]
    exact one_change hl x v U p hp
  · simp [hp]

theorem move_lower (hl : ∀ a, 2 ≤ (l a).val) (x : Rect.Site l) (v : g.image)
    (U : Rect.Configuration g l) :
    w v ≤ 2 * localCost x U + 2 * localCost x (move x v U) := by
  have hface (V : Rect.Configuration g l) :
      w (Rect.plaquette V x 0 timeAxis) ≤ localCost x V := by
    let p : Face l := (x,⟨(0,timeAxis),by decide⟩)
    have hp : touches x p := ⟨rfl,Or.inl rfl⟩
    have hh := Finset.single_le_sum (s := Finset.univ)
      (f := fun q => if touches x q then observable q V else 0)
      (fun q _ => ite_nonneg (face_nonneg q V) le_rfl) (Finset.mem_univ p)
    rw [if_pos hp] at hh
    exact hh
  have hu := hface U
  have hv := hface (move x v U)
  rw [at_link hl _ _ _ (by decide)] at hv
  have hw := w_mul (Rect.plaquette U x 0 timeAxis)⁻¹ (Rect.plaquette U x 0 timeAxis * v⁻¹)
  rw [inv_mul_cancel_left, w_inv, w_inv] at hw
  linarith only [hw, hu, hv]

end Mirror
