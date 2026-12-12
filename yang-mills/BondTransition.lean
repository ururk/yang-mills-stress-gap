import BondBase

/-! Any partition that distinguishes the two opposite time levels has a
crossing between consecutive horizontal links in the space-time plane. -/
noncomputable section
namespace Bond
open YangMills (Axis timeAxis)
open Slice

def plane : YangMills.Directions := ⟨(0,timeAxis),by decide⟩

theorem sides (h : ℕ+) (i : Fin 4) (a : Axis) : 2 ≤ (shape h i a).val := by
  simp only [shape,Rect.oriented,Function.comp_apply,Rect.sizes]
  exact (Nat.le_mul_of_pos_right 2 (le_max_right _ 1)).trans
    (Nat.le_mul_of_pos_right _ h.property)

theorem corners {l : Rect.Size} (hl : ∀ a, 2 ≤ (l a).val) (x : Rect.Site l) :
    let e0 : Rect.Site l := Pi.single (0:Axis) 1
    let et : Rect.Site l := Pi.single timeAxis 1
    x ≠ x + e0 ∧ x ≠ x + et ∧ x ≠ x + e0 + et ∧
      x + et ≠ x + e0 ∧ x + et ≠ x + e0 + et := by
  have hne (a : Axis) : x a ≠ x a + 1 := by
    intro he
    have hz := add_left_cancel (he.symm.trans (add_zero _).symm)
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (hl a), ZMod.val_zero] at hv
    contradiction
  have ht : (0:Axis) ≠ timeAxis := by decide
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro he
    exact hne 0 (by simpa using congrFun he 0)
  · intro he
    exact hne timeAxis (by simpa using congrFun he timeAxis)
  · intro he
    exact hne 0 (by simpa [ht] using congrFun he 0)
  · intro he
    exact hne 0 (by simpa [ht] using congrFun he 0)
  · intro he
    exact hne 0 (by simpa [ht] using congrFun he 0)

theorem transition (h : ℕ+) (i : Fin 4) (P : Rect.Edge (shape h i) → Prop)
    (ha : ∀ e, level (3*h.val) e → P e)
    (hb : ∀ e, level h.val e → ¬ P e) :
    ∃ x : Rect.Site (shape h i), ¬ P (x,0) ∧ P (x + Pi.single timeAxis 1,0) := by
  let line (n : ℕ) : Rect.Site (shape h i) :=
    Pi.single timeAxis ((h.val+n : ℕ) : ZMod (shape h i timeAxis).val)
  have hv (n : ℕ) (hn : n ≤ 2*h.val) : level (h.val+n) (line n,0) := by
    have hh : 0 < h.val := h.property
    simp only [level,line,Pi.single_eq_same]
    exact ZMod.val_natCast_of_lt (by rw [shape_time]; omega)
  have hs (n : ℕ) : line (n+1) = line n + Pi.single timeAxis 1 := by
    funext a
    by_cases ha' : a = timeAxis
    · subst a
      simp [line,← add_assoc]
    simp [line,ha']
  by_contra hn
  have no (n : ℕ) : ¬ P (line n,0) := by
    induction n with
    | zero => exact hb _ (hv 0 (Nat.zero_le _))
    | succ n ih =>
      rw [hs]
      exact fun hp => hn ⟨line n,ih,hp⟩
  exact no (2*h.val) (ha _ (by
    rw [show 3*h.val = h.val+2*h.val by omega]
    exact hv _ le_rfl))

end Bond
