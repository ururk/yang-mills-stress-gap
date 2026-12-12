import BondTarget

/-! Average the two-copy density over exchanges off the boundary, and
retain its odd part under exchange of the first boundary. -/
noncomputable section
namespace Bond
open Slice WilsonCut
open scoped Classical

abbrev Mask (E : Type) := E → Bool

variable {E X : Type}

def bulk (A B : E → Prop) (s : Mask E) (e : E) := ¬ A e ∧ ¬ B e ∧ s e = true

def full (A B : E → Prop) (s : Mask E) (e : E) := A e ∨ bulk A B s e

def project [Fintype E] (A B : E → Prop) (d : Pair E X → ℝ) (z : Pair E X) :=
  (∑ s : Mask E, (d (flipAt (bulk A B s) z) - d (flipAt (full A B s) z))) /
    (2 * (Fintype.card (Mask E) : ℝ))

theorem flip_comm (P Q : E → Prop) (z : Pair E X) :
    flipAt P (flipAt Q z) = flipAt Q (flipAt P z) := by
  apply Prod.ext <;> funext e <;> by_cases hp : P e <;> by_cases hq : Q e <;>
    simp [flipAt,splice,hp,hq]

theorem flip_invol (P : E → Prop) (z : Pair E X) : flipAt P (flipAt P z) = z := by
  apply Prod.ext <;> funext e <;> by_cases hp : P e <;> simp [flipAt,splice,hp]

theorem flip_full (A B : E → Prop) (s : Mask E) (z : Pair E X) :
    flipAt (full A B s) z = flipAt A (flipAt (bulk A B s) z) := by
  apply Prod.ext <;> funext e <;> by_cases ha : A e <;> simp [flipAt,splice,bulk,full,ha]

private def toggle (P : E → Prop) (s : Mask E) : Mask E :=
  fun e => if P e then !(s e) else s e

private theorem toggle_twice (P : E → Prop) : Function.Involutive (toggle P) := by
  intro s
  funext e
  by_cases h : P e <;> simp [toggle,h]

private theorem exchange_mask (A B P : E → Prop) (ha : ∀ e, A e → P e)
    (hb : ∀ e, B e → ¬P e) (s : Mask E) (z : Pair E X) :
    flipAt P (flipAt (bulk A B s) z) = flipAt (full A B (toggle P s)) z := by
  apply Prod.ext <;> funext e <;> by_cases h : P e
  all_goals
    first
    | have h' : ¬B e := fun he => hb e he h
      by_cases he : A e <;> cases hs : s e <;> simp [flipAt,splice,bulk,full,toggle,h,h',he,hs]
    | have h' : ¬A e := fun he => h (ha e he)
      simp [flipAt,splice,bulk,full,toggle,h,h']

theorem project_zero [Fintype E] (A B : E → Prop) (d : Pair E X → ℝ) (P : E → Prop)
    (ha : ∀ e, A e → P e) (hb : ∀ e, B e → ¬P e)
    (hi : ∀ z, d (flipAt P z) = d z) (z : Pair E X) : project A B d z = 0 := by
  have he : (∑ s : Mask E, d (flipAt (bulk A B s) z)) =
      ∑ s : Mask E, d (flipAt (full A B s) z) := by
    refine Fintype.sum_equiv (toggle_twice P).toPerm _ _ fun s => ?_
    exact (hi (flipAt (bulk A B s) z)).symm.trans
      (congrArg d (exchange_mask A B P ha hb s z))
  rw [project,Finset.sum_sub_distrib,he,sub_self,zero_div]

end Bond
