import ChessGrid
import BondTarget

/-! A square of horizontal links, indexed by the second spatial coordinate
and time, sits between the two prescribed boundary slices. A change of
color across a grid edge selects a mixed plaquette. -/
noncomputable section
namespace Chess
open Slice
open YangMills (Axis timeAxis)
open scoped Classical

def axis (d : Bool × Bool) : Axis := if d.1 then timeAxis else 1

theorem axis_pos (d : Bool × Bool) : 0 < axis d := by
  unfold axis
  split <;> decide

def color {n : ℕ} (p : Grid n) : Bool × Bool :=
  (decide (p.1.val % 2 = 0), decide (p.2.val % 2 = 0))

variable (h : ℕ+) (i : Fin 4)

private def pt (j k : ℕ) : Rect.Site (shape h i) :=
  fun a => if a = 1 then j else if a = timeAxis then h.val + k else 0

private theorem pt_row (j k : ℕ) (hj : j ≤ 2*h.val) : (pt h i j k 1).val = j := by
  have hh : 0 < h.val := h.property
  have hs : 4*h.val ≤ (shape h i 1).val := by
    simp only [shape,Rect.oriented,Function.comp_apply,Rect.sizes,Seam.step]
    split <;> simp
  simp only [pt,if_true]
  exact ZMod.val_natCast_of_lt (by omega)

private theorem pt_col (j k : ℕ) (hk : k ≤ 2*h.val) :
    (pt h i j k timeAxis).val = h.val+k := by
  have hh : 0 < h.val := h.property
  simp only [pt,show timeAxis ≠ 1 by decide,if_false,if_true]
  rw [← Nat.cast_add]
  exact ZMod.val_natCast_of_lt (by rw [shape_time]; omega)

private theorem pt_right (j k : ℕ) :
    pt h i j k + Pi.single (1:Axis) 1 = pt h i (j+1) k := by
  funext a
  by_cases ha : a = 1
  · subst a
    simp [pt]
  simp [pt,ha]

private theorem pt_up (j k : ℕ) :
    pt h i j k + Pi.single timeAxis 1 = pt h i j (k+1) := by
  funext a
  by_cases ha : a = timeAxis
  · subst a
    simp [pt,show timeAxis ≠ 1 by decide,add_assoc]
  simp [pt,ha]

private def dx (d : Bool × Bool) := if d.1 then d.2.toNat else 0
private def dy (d : Bool × Bool) := if d.1 then 0 else d.2.toNat

def place (d : Bool × Bool) (p : Grid (2*h.val)) : Rect.Site (shape h i) :=
  pt h i (p.1.val + dx d) (p.2.val + dy d)

private theorem place_coords (d : Bool × Bool) (p : Grid (2*h.val)) :
    ((place h i d p) 1).val = p.1.val + dx d ∧
    ((place h i d p) timeAxis).val = h.val + (p.2.val + dy d) := by
  have hx : dx d ≤ 1 := by rcases d with ⟨_|_,_|_⟩ <;> decide
  have hy : dy d ≤ 1 := by rcases d with ⟨_|_,_|_⟩ <;> decide
  exact ⟨pt_row h i _ _ (by omega),pt_col h i _ _ (by omega)⟩

theorem place_injective (d : Bool × Bool) : Function.Injective (place h i d) := by
  intro p q he
  have hp := place_coords h i d p
  rw [he] at hp
  have hq := place_coords h i d q
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem place_bounds (d : Bool × Bool) (p : Grid (2*h.val)) (y : Rect.Site (shape h i))
    (hy : y = place h i d p ∨ y = place h i d p + Pi.single (axis d) 1) :
    p.1.val ≤ (y 1).val ∧ (y 1).val ≤ p.1.val + 1 ∧
    h.val + p.2.val ≤ (y timeAxis).val ∧ (y timeAxis).val ≤ h.val + p.2.val + 1 := by
  have hx : dx d ≤ 1 := by rcases d with ⟨_|_,_|_⟩ <;> decide
  have hv : dy d ≤ 1 := by rcases d with ⟨_|_,_|_⟩ <;> decide
  rcases hy with rfl | rfl
  · have := place_coords h i d p
    omega
  unfold place axis
  by_cases ha : d.1 = true
  · have hc : dy d = 0 := by simp [dy,ha]
    rw [if_pos ha,hc,add_zero,pt_up,pt_row _ _ _ _ (by omega),pt_col _ _ _ _ (by omega)]
    omega
  have hc : dx d = 0 := by simp [dx,ha]
  rw [if_neg ha,hc,add_zero,pt_right,pt_row _ _ _ _ (by omega),pt_col _ _ _ _ (by omega)]
  omega

theorem embed (P : Rect.Edge (shape h i) → Prop) (hc : Bond.Cut h P) :
    ∃ v : Grid (2*h.val+1) → Bool, (∀ j, v (j,0) = false) ∧
      (∀ j, v (j,Fin.last (2*h.val)) = true) ∧ ∀ p, mixedCell v p →
        ∃ d, (P (place h i d p,0) ↔ ¬P (place h i d p + Pi.single (axis d) 1,0)) := by
  let v (q : Grid (2*h.val+1)) := decide (P (pt h i q.1.val q.2.val,0))
  refine ⟨v,?_,?_,?_⟩
  · intro j
    apply decide_eq_false
    apply hc.2
    exact pt_col h i j.val 0 (Nat.zero_le _)
  · intro j
    apply decide_eq_true
    apply hc.1
    exact (pt_col h i j.val (2*h.val) le_rfl).trans (by omega)
  intro p hp
  by_contra hn
  have he (d : Bool × Bool) :
      P (place h i d p,0) = P (place h i d p + Pi.single (axis d) 1,0) := by
    have hh : ¬ (P (place h i d p,0) ↔ ¬P (place h i d p + Pi.single (axis d) 1,0)) :=
      fun h' => hn ⟨d,h'⟩
    apply propext
    tauto
  have hr : P (pt h i p.1.val p.2.val,0) = P (pt h i (p.1.val+1) p.2.val,0) := by
    rw [← pt_right]
    exact he (false,false)
  have hu : P (pt h i p.1.val p.2.val,0) = P (pt h i p.1.val (p.2.val+1),0) := by
    rw [← pt_up]
    exact he (true,false)
  have hd : P (pt h i (p.1.val+1) p.2.val,0) = P (pt h i (p.1.val+1) (p.2.val+1),0) := by
    rw [← pt_up]
    exact he (true,true)
  apply hp
  simp [v,← hr,← hu,← hd]

end Chess
