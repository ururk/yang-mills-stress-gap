import FrostBase
import BalanceSurface

/-! Two families of open plaquettes in direction two. The spatial faces
lie on the reference slice at time h. The temporal faces use all times. -/
noncomputable section
namespace Frost
open Finset Slice
open YangMills (Axis Directions timeAxis)
open scoped Classical

private def coords (l : Rect.Size) (n : ℕ) (onSlice : Bool) (a : Axis) :
    Finset (ZMod (l a).val) :=
  if a = 2 then univ.erase (↑((l a).val - 1 : ℕ))
  else if onSlice ∧ a = timeAxis then {↑n} else univ

private def sites (l : Rect.Size) (n : ℕ) (onSlice : Bool) : Finset (Rect.Site l) :=
  Fintype.piFinset (coords l n onSlice)

def spatial (h : ℕ+) (i : Fin 4) : Finset (Seam.Face (shape h i)) :=
  sites (shape h i) h.val true ×ˢ (univ.filter (fun d : Directions => d.val.2 = 2))

def temporal (h : ℕ+) (i : Fin 4) : Finset (Seam.Face (shape h i)) :=
  sites (shape h i) h.val false ×ˢ
    (univ.filter (fun d : Directions => d.val.1 = 2 ∧ d.val.2 = timeAxis))

private theorem open_end {l : Rect.Size} {n : ℕ} {s : Bool} {x : Rect.Site l}
    (hx : x ∈ sites l n s) : (x 2).val + 1 < (l 2).val := by
  have he := Fintype.mem_piFinset.mp hx (2:Axis)
  simp only [coords, if_true, mem_erase, mem_univ, and_true] at he
  have hv : (x 2).val ≠ (l 2).val - 1 := fun h =>
    he ((ZMod.natCast_zmod_val _).symm.trans (congrArg Nat.cast h))
  have hu := (x 2).val_lt
  omega

theorem width_le (h : ℕ+) (i : Fin 4) : 4*h.val ≤ (shape h i 2).val := by
  let a := Equiv.swap timeAxis i (2:Axis)
  change 4*h.val ≤ 2 * max (Seam.step 2 i a) 1 * h.val
  exact Nat.mul_le_mul_right h.val (Nat.mul_le_mul_left 2
    ((Seam.step_ge 2 i a).trans (le_max_left _ _)))

theorem spatial_spec (h : ℕ+) (i : Fin 4) (p : Seam.Face (shape h i))
    (hp : p ∈ spatial h i) :
    (p.1 timeAxis).val = h.val ∧ p.2.val.2 = 2 ∧
      (p.1 2).val+1 < (shape h i 2).val := by
  obtain ⟨hx,hd⟩ := mem_product.mp hp
  refine ⟨?_, (mem_filter.mp hd).2, open_end hx⟩
  have he := Fintype.mem_piFinset.mp hx timeAxis
  simp only [coords, if_neg (show timeAxis ≠ (2:Axis) by decide), and_self, if_true,
    mem_singleton] at he
  rw [he, ZMod.val_natCast_of_lt]
  rw [shape_time]
  exact lt_mul_of_one_lt_left h.property (by decide)

theorem temporal_spec (h : ℕ+) (i : Fin 4) (p : Seam.Face (shape h i))
    (hp : p ∈ temporal h i) :
    p.2.val.1 = 2 ∧ p.2.val.2 = timeAxis ∧ (p.1 2).val+1 < (shape h i 2).val := by
  obtain ⟨hx,hd⟩ := mem_product.mp hp
  obtain ⟨ha,hb⟩ := (mem_filter.mp hd).2
  exact ⟨ha,hb,open_end hx⟩

private theorem sites_card (l : Rect.Size) (n : ℕ) (s : Bool) :
    (sites l n s).card =
      (l 0).val * (l 1).val * ((l 2).val - 1) * (if s then 1 else (l timeAxis).val) := by
  rw [sites, Fintype.card_piFinset, Fin.prod_univ_four]
  have h₀ : (0:Axis) ≠ timeAxis := by decide
  have h₁ : (1:Axis) ≠ timeAxis := by decide
  have h₃ : (3:Axis) = timeAxis := rfl
  cases s <;> simp [coords, h₀, h₁, h₃, show timeAxis ≠ (2:Axis) by decide,
    show (0:Axis) ≠ 2 by decide, show (1:Axis) ≠ 2 by decide, ZMod.card]

private theorem factors (l : Rect.Size) :
    Fintype.card (Rect.Site l) = (l 0).val * (l 1).val * (l 2).val * (l timeAxis).val := by
  rw [Fintype.card_pi, Fin.prod_univ_four]
  simp only [ZMod.card]
  rfl

theorem sizes (h : ℕ+) (i : Fin 4) :
    let l := shape h i
    let V := Fintype.card (Rect.Site l)
    let n := (temporal h i).card + 4*h.val * (spatial h i).card
    (3*V-n)*(l 2).val ≤ 3*V ∧ n ≤ 3*V := by
  let l := shape h i
  let A := (l 0).val * (l 1).val
  let M := 3 * A * (l timeAxis).val
  let n := (temporal h i).card + 4*h.val * (spatial h i).card
  have hd : (univ.filter (fun d : Directions => d.val.2 = 2)).card = 2 := by decide
  have ht : (univ.filter (fun d : Directions =>
      d.val.1 = 2 ∧ d.val.2 = timeAxis)).card = 1 := by decide
  have hh : 4*h.val = (l timeAxis).val := (shape_time h i).symm
  have hn : n = M * ((l 2).val-1) := by
    unfold n
    rw [temporal, spatial, card_product, card_product, ht, hd,
      sites_card, sites_card, hh]
    simp only [M, A, l, if_true, Bool.false_eq_true, if_false]
    ring
  have hv : 3 * Fintype.card (Rect.Site l) = M * (l 2).val := by
    rw [factors]
    unfold M A
    ring
  have he : 3 * Fintype.card (Rect.Site l) = n + M := by
    rw [hv, hn, ← Nat.mul_succ, Nat.succ_eq_add_one]
    exact congrArg (M * ·) (Nat.sub_add_cancel (l 2).property).symm
  change (3*Fintype.card (Rect.Site l)-n)*(l 2).val ≤ 3*Fintype.card (Rect.Site l) ∧
    n ≤ 3*Fintype.card (Rect.Site l)
  rw [he, Nat.add_sub_cancel_left]
  exact ⟨(hv.symm.trans he).le, Nat.le_add_right _ _⟩

end Frost
