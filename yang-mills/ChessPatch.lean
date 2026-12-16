import ChessProbe

/-! Three binary choices suffice to specify any plaquette with
different horizontal labels. They can be reused at every site. -/
noncomputable section
namespace Chess
open YangMills (Axis GaugeGroup)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

abbrev Mark := Bool × Bool × Bool

def patch (a : Axis) (b : Mark) (x : Rect.Site l) (e : Rect.Edge l) : Prop :=
  if e.2 = a then (if e.1 = x then b.2.1 = true else b.2.2 = true)
  else (if e.1 = x then b.1 = true else ¬ b.1 = true)

theorem offset_ne (hl : ∀ a, 2 ≤ (l a).val) (a : Axis) (x : Rect.Site l) :
    x + Pi.single a 1 ≠ x := by
  intro he
  have hf : x a + 1 = x a := by simpa using congrFun he a
  have hv := congrArg ZMod.val (add_left_cancel (hf.trans (add_zero _).symm))
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (hl a), ZMod.val_zero] at hv
  contradiction

theorem patch_opp (hl : ∀ a, 2 ≤ (l a).val) (a : Axis) (ha : 0 < a) (b : Mark)
    (x : Rect.Site l) :
    patch a b x (x,0) ↔ ¬patch a b x (x + Pi.single a 1,0) := by
  simp [patch,ha.ne,offset_ne hl]

theorem patch_matches (hl : ∀ a, 2 ≤ (l a).val) (a : Axis) (ha : 0 < a)
    (x : Rect.Site l) (P : Rect.Edge l → Prop) (hp : P (x,0) ↔ ¬ P (x + Pi.single a 1,0)) :
    ∃ b : Mark, ∀ z : Bond.Twins g l,
      Seam.observable (x,dir a ha) (Bond.flipAt (patch a b x) z).1 =
      Seam.observable (x,dir a ha) (Bond.flipAt P z).1 := by
  let b : Mark := (decide (P (x,0)),decide (P (x,a)),decide (P (x + Pi.single (0:Axis) 1,a)))
  have ho : ¬ P (x,0) ↔ P (x + Pi.single a 1,0) := by rw [hp,not_not]
  refine ⟨b,fun z => ?_⟩
  change Mirror.w (Rect.plaquette _ x 0 a) = Mirror.w (Rect.plaquette _ x 0 a)
  simp [Rect.plaquette,Bond.flipAt,WilsonCut.splice,patch,b,ha.ne,offset_ne hl,ho]

end Chess
