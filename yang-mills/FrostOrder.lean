import ChessMoment

/-! Keep temporal plaquettes between successive time layers, omitting
only the closing step of the time circle. -/
noncomputable section
namespace Frost
open Finset
open Seam (Face)
open YangMills (Axis Directions timeAxis)
open scoped Classical WilsonCut

private def lastTime (l : Rect.Size) : ZMod (l timeAxis).val := ↑((l timeAxis).val-1)

def openFaces (l : Rect.Size) : Finset (Face l) :=
  (univ.filter (fun x : Rect.Site l => ¬ x timeAxis = lastTime l)) ×ˢ
    (univ.filter (fun d : Directions => d.val.2 = timeAxis))

private theorem level_card (l : Rect.Size) :
    (univ.filter (fun x : Rect.Site l => x timeAxis = lastTime l)).card *
      (l timeAxis).val = Fintype.card (Rect.Site l) := by
  let T := ZMod (l timeAxis).val
  let F (t : T) (x : Rect.Site l) := if x timeAxis = t then (1:ℕ) else 0
  have ht (t : T) : (∑ x, F (lastTime l) x) = ∑ x, F t x := by
    let b : Rect.Site l := Pi.single timeAxis (t - lastTime l)
    refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun x => ?_
    have he : x timeAxis + (t - lastTime l) = t ↔ x timeAxis = lastTime l := by
      rw [eq_sub_iff_add_eq.symm,sub_sub_cancel]
    change (if x timeAxis = lastTime l then (1:ℕ) else 0) =
      (if (x+b) timeAxis = t then 1 else 0)
    simp only [Pi.add_apply,show b timeAxis = t - lastTime l from Pi.single_eq_same ..,he]
  calc
    _ = ∑ _ : T, ∑ x, F (lastTime l) x := by
      simp only [F,Finset.sum_boole,Nat.cast_id,sum_const,card_univ,T,ZMod.card,smul_eq_mul]
      exact Nat.mul_comm _ _
    _ = ∑ t : T, ∑ x, F t x := Finset.sum_congr rfl fun t _ => ht t
    _ = _ := by
      rw [sum_comm]
      have he (x : Rect.Site l) : (∑ t : T, F t x) = 1 :=
        Fintype.sum_ite_eq (x timeAxis) (fun _ => (1:ℕ))
      simp only [he,sum_const,card_univ,smul_eq_mul,mul_one]

theorem openFaces_card (l : Rect.Size) :
    (3*Fintype.card (Rect.Site l) - (openFaces l).card) * (l timeAxis).val =
      3*Fintype.card (Rect.Site l) ∧
      (openFaces l).card ≤ 3*Fintype.card (Rect.Site l) := by
  have hd : (univ.filter (fun d : Directions => d.val.2 = timeAxis)).card = 3 := by decide
  have hc := card_filter_add_card_filter_not (s := univ)
    (fun x : Rect.Site l => x timeAxis = lastTime l)
  rw [card_univ] at hc
  rw [openFaces,card_product,hd]
  have he : 3*Fintype.card (Rect.Site l) -
      (univ.filter (fun x : Rect.Site l => ¬ x timeAxis = lastTime l)).card * 3 =
      3*(univ.filter (fun x : Rect.Site l => x timeAxis = lastTime l)).card := by omega
  rw [he,Nat.mul_assoc,level_card]
  exact ⟨rfl,by omega⟩

variable {l : Rect.Size} {p q : Face l}

def first (p : Face l) : Rect.Edge l := (p.1,p.2.val.1)

def openAt (a : Axis) (p : Face l) : Prop :=
  p.2.val.2 = a ∧ (p.1 a).val + 1 < (l a).val

theorem open_time (hp : p ∈ openFaces l) : openAt timeAxis p := by
  have hn : p.1 timeAxis ≠ lastTime l := (mem_filter.mp (mem_product.mp hp).1).2
  have ht : (p.1 timeAxis).val ≠ (l timeAxis).val-1 := by
    intro he
    apply hn
    exact (ZMod.natCast_zmod_val _).symm.trans (congrArg Nat.cast he)
  have hx := (p.1 timeAxis).val_lt
  exact ⟨(mem_filter.mp (mem_product.mp hp).2).2,by omega⟩

variable {a : Axis}

theorem distinct (hp : openAt a p) (hq : openAt a q) (hne : q ≠ p) :
    first q ≠ first p := by
  intro he
  apply hne
  obtain ⟨hx,hd⟩ := Prod.mk.inj he
  exact Prod.ext hx (Subtype.ext (Prod.ext hd (hq.1.trans hp.1.symm)))

theorem later (hq : openAt a q) (hle : (p.1 a).val ≤ (q.1 a).val) :
    q.1 + Pi.single q.2.val.2 1 ≠ p.1 := by
  obtain ⟨he',hx⟩ := hq
  have ho : (1 : ZMod (l a).val).val = 1 := ZMod.val_one'' (by omega)
  intro he
  rw [he'] at he
  have hc := congrArg ZMod.val (congrFun he a)
  rw [Pi.add_apply,Pi.single_eq_same,ZMod.val_add_of_lt (by omega),ho] at hc
  omega

end Frost
