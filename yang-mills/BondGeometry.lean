import BondBase

/-! Opposite slices of the four-dimensional torus are 2h links apart.
For an edge of a plaquette there are three transverse directions and at
most two incident plaquettes in each such direction. -/
noncomputable section
namespace Bond
open Finset Slice
open YangMills (Axis Directions timeAxis)
open scoped Classical WilsonCut

variable {l : Rect.Size}

private def ramp (h t : ℕ) :=
  if t ≤ h then h-t else if t ≤ 3*h then t-h else 5*h-t

private theorem consecutive {m h : ℕ} [NeZero m] (hm : m = 2*2*h) (x : ZMod m) :
    ramp h x.val ≤ ramp h (x+1).val + 1 ∧ ramp h (x+1).val ≤ ramp h x.val + 1 := by
  have hx := x.val_lt
  have ho : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
  by_cases he : x.val + (1 : ZMod m).val < m
  · rw [ZMod.val_add_of_lt he,ho]
    unfold ramp
    split_ifs <;> omega
  rw [ZMod.val_add_of_le (le_of_not_gt he),ho]
  unfold ramp
  split_ifs <;> omega

private theorem time_support (p : Face l) (e : Rect.Edge l) (he : e ∈ support p) :
    e.1 timeAxis = p.1 timeAxis ∨ e.1 timeAxis = p.1 timeAxis + 1 := by
  have step (a : Axis) : (p.1 + Pi.single a 1 : Rect.Site l) timeAxis = p.1 timeAxis ∨
      (p.1 + Pi.single a 1 : Rect.Site l) timeAxis = p.1 timeAxis + 1 := by
    by_cases ha : timeAxis = a
    · subst a
      simp
    simp [Pi.single_eq_of_ne ha]
  simp only [support,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact step _
  · exact step _
  · exact Or.inl rfl

theorem height (h : ℕ+) (i : Fin 4) :
    ∃ height : Rect.Edge (shape h i) → ℕ,
      (∀ e, level (3*h.val) e → 2*h.val ≤ height e) ∧
      (∀ e, level h.val e → height e = 0) ∧
      ∀ p : Face (shape h i), ∀ e ∈ support p, ∀ f ∈ support p, height e ≤ height f + 1 := by
  refine ⟨fun e => ramp h.val (e.1 timeAxis).val, ?_, ?_, ?_⟩
  · intro e he
    unfold level at he
    dsimp only
    rw [he]
    unfold ramp
    split_ifs <;> omega
  · intro e he
    unfold level at he
    simp [he,ramp]
  intro p e he f hf
  dsimp only
  have hh := consecutive (shape_time h i) (p.1 timeAxis)
  rcases time_support p e he with ha | ha <;>
    rcases time_support p f hf with hb | hb <;> rw [ha,hb] <;> omega

private def axes (a : Axis) := univ.filter fun d : Directions => d.val.1 = a ∨ d.val.2 = a

private theorem axes_card (a : Axis) : (axes a).card = 3 := by
  fin_cases a <;> decide

private def around (e : Rect.Edge l) (d : Directions) : Finset (Face l) :=
  {(e.1,d), ((if d.val.1 = e.2 then e.1 - Pi.single d.val.2 1 else e.1 - Pi.single d.val.1 1),d)}

private theorem incident (e : Rect.Edge l) (p : Face l) (he : e ∈ support p) :
    p ∈ (axes e.2).biUnion (around e) := by
  obtain ⟨x,d⟩ := p
  have hn := d.property.ne
  simp only [support,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    refine mem_biUnion.mpr ⟨d,by simp [axes],?_⟩ <;> simp [around,hn]

theorem degree_sharp (p : Face l) :
    (univ.filter (fun j : Face l => ∃ e ∈ support p, e ∈ support j)).card ≤ 24 := by
  have hd (e : Rect.Edge l) : ((axes e.2).biUnion (around e)).card ≤ 6 := by
    apply (card_biUnion_le_card_mul _ _ 2 (fun _ _ => card_le_two)).trans
    rw [axes_card]
  have hs : (support p).card ≤ 4 := card_le_four
  refine (card_le_card ?_).trans
    ((card_biUnion_le_card_mul (support p) _ 6 (fun e _ => hd e)).trans (Nat.mul_le_mul_right 6 hs))
  intro j hj
  obtain ⟨e,he,hj⟩ := (mem_filter.mp hj).2
  exact mem_biUnion.mpr ⟨e,he,incident e j hj⟩

theorem degree (p : Face l) :
    (univ.filter (fun j : Face l => ∃ e ∈ support p, e ∈ support j)).card ≤ 96 :=
  (degree_sharp p).trans (by decide)

theorem face_card (h : ℕ+) (i : Fin 4) :
    Fintype.card (Face (shape h i)) ≤ 6*(8*h.val)^4 := by
  have hs (a : Axis) : (shape h i a).val ≤ 8*h.val := by
    simp only [shape,Rect.oriented,Function.comp_apply,Rect.sizes,Seam.step]
    split <;> simp
  unfold Face Rect.Site
  rw [Fintype.card_prod,Fintype.card_pi,show Fintype.card Directions = 6 by decide,
    Nat.mul_comm _ 6]
  simp only [ZMod.card]
  have hb : (∏ a : Axis, (shape h i a).val) ≤ ∏ _ : Axis, 8*h.val :=
    prod_le_prod' (fun a _ => hs a)
  simpa using Nat.mul_le_mul_left 6 hb

end Bond
