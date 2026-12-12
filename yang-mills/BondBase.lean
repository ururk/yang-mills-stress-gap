import SliceWilson
import SliceFreeze

/-! Positive plaquette expansion for two independent configurations. -/
noncomputable section
namespace Bond
open YangMills (Directions timeAxis)
open scoped Classical WilsonCut

def piece {I : Type} [Fintype I] [DecidableEq I] (w : I → ℝ) (c : ℝ) (s : Finset I) :=
  ∏ p : I, if p ∈ s then w p - c else c

def Separates {E I : Type} (links : I → Finset E) (A B : E → Prop) (s : Finset I) : Prop :=
  ∃ P : E → Prop, (∀ e, A e → P e) ∧ (∀ e, B e → ¬ P e) ∧
    ∀ p ∈ s, (∀ e ∈ links p, P e) ∨ (∀ e ∈ links p, ¬ P e)

abbrev Face (l : Rect.Size) := Rect.Site l × Directions

def support {l : Rect.Size} (p : Face l) : Finset (Rect.Edge l) :=
  let x := p.1
  let i := p.2.val.1
  let j := p.2.val.2
  {(x,i), (x + Pi.single i 1,j), (x + Pi.single j 1,i), (x,j)}

def level {l : Rect.Size} (n : ℕ) (e : Rect.Edge l) : Prop := (e.1 timeAxis).val = n

end Bond
