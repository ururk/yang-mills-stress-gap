import SliceChain
import SliceWilson

/-! Any ordering of the spatial links reveals one new edge at a time.
The number of such edges is three times the size of a spatial slice. -/
noncomputable section
namespace Slice
open YangMills (Axis timeAxis)
open Finset
open scoped Classical

variable {I : Type}

def enumerate (S : Finset I) (e : Fin S.card ≃ S) : Reveal S where
  count := S.card
  seen k := (univ.filter fun j : Fin S.card => j.val < k).image (fun j => (e j).val)
  start := by simp
  last := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact (e j).property
    · intro hx
      refine mem_image.mpr ⟨e.symm ⟨x,hx⟩, mem_filter.mpr ⟨mem_univ _, Fin.isLt _⟩, ?_⟩
      simp
  step _ := image_subset_image (monotone_filter_right _ fun _ _ hj => Nat.lt_succ_of_lt hj)

theorem enumerate_step [DecidableEq I] (S : Finset I) (e : Fin S.card ≃ S)
    {j : ℕ} (hj : j < S.card) :
    (enumerate S e).seen (j+1) = insert (e ⟨j,hj⟩).val ((enumerate S e).seen j) := by
  ext x
  simp only [enumerate, mem_image, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨k,hk,rfl⟩
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with he|hl
    · left
      rw [show k = ⟨j,hj⟩ from Fin.ext he]
    exact Or.inr ⟨k,hl,rfl⟩
  · rintro (rfl|⟨k,hk,rfl⟩)
    · exact ⟨⟨j,hj⟩,Nat.lt_succ_self j,rfl⟩
    · exact ⟨k,Nat.lt_succ_of_lt hk,rfl⟩

theorem enumerate_fresh (S : Finset I) (e : Fin S.card ≃ S)
    {j : ℕ} (hj : j < S.card) : (e ⟨j,hj⟩).val ∉ (enumerate S e).seen j := by
  intro h
  simp only [enumerate, mem_image, mem_filter, mem_univ, true_and] at h
  obtain ⟨k,hk,he⟩ := h
  have he' : k = ⟨j,hj⟩ := e.injective (Subtype.ext he)
  simp only [he', lt_self_iff_false] at hk

def boundary (h : ℕ+) (i : Fin 4) : Finset (Rect.Edge (shape h i)) :=
  univ.filter (Rect.atSlice h.val)

theorem mem_boundary (h : ℕ+) (i : Fin 4) (e : Rect.Edge (shape h i)) :
    e ∈ boundary h i ↔ Rect.atSlice h.val e := by simp [boundary]

theorem boundary_card (h : ℕ+) (i : Fin 4) :
    (boundary h i).card * (4*h.val) = 3 * Fintype.card (Rect.Site (shape h i)) := by
  let l := shape h i
  have hl : (l timeAxis).val = 4*h.val := shape_time h i
  let T := ZMod (l timeAxis).val
  let F (t : T) (e : Rect.Edge l) : ℕ :=
    if e.1 timeAxis = t ∧ e.2 ≠ timeAxis then 1 else 0
  have hv := ZMod.val_natCast_of_lt
    (show h.val < (l timeAxis).val by
      rw [hl]
      exact lt_mul_of_one_lt_left h.property (by decide : 1 < (4:ℕ)))
  have hc : (boundary h i).card = ∑ e : Rect.Edge l, F h.val e := by
    have he (e : Rect.Edge l) : Rect.atSlice h.val e ↔
        e.1 timeAxis = (h.val : T) ∧ e.2 ≠ timeAxis := by
      rw [Rect.atSlice, ← (ZMod.val_injective (l timeAxis).val).eq_iff, hv]
    simp only [F, ← he, Finset.sum_boole, Nat.cast_id]
    rfl
  have hh (t : T) : (∑ e : Rect.Edge l, F h.val e) = ∑ e : Rect.Edge l, F t e := by
    let b : Rect.Site l := Pi.single timeAxis (t - (h.val : T))
    refine Fintype.sum_equiv ((Equiv.addRight b).prodCongr (Equiv.refl Axis)) _ _ ?_
    rintro ⟨x,a⟩
    have he : x timeAxis + (t - (h.val : T)) = t ↔ x timeAxis = (h.val : T) := by
      rw [eq_sub_iff_add_eq.symm, sub_sub_cancel]
    change (if x timeAxis = (h.val : T) ∧ a ≠ timeAxis then 1 else 0) =
      (if (x + b) timeAxis = t ∧ a ≠ timeAxis then 1 else 0)
    simp only [Pi.add_apply, show b timeAxis = t - (h.val : T) from Pi.single_eq_same .., he]
  calc
    _ = ∑ _ : T, (boundary h i).card := by
      simp only [T, sum_const, card_univ, ZMod.card, hl, smul_eq_mul]
      exact Nat.mul_comm _ _
    _ = ∑ t : T, ∑ e : Rect.Edge l, F t e :=
      sum_congr rfl fun t _ => hc.trans (hh t)
    _ = ∑ e : Rect.Edge l, if e.2 ≠ timeAxis then (1:ℕ) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : e.2 = timeAxis <;> simp [F, he, -Finset.sum_boole]
      exact Fintype.sum_ite_eq (e.1 timeAxis) (fun _ => (1:ℕ))
    _ = _ := by
      have ha : (∑ a : Axis, if a ≠ timeAxis then (1:ℕ) else 0) = 3 := by decide
      rw [Fintype.sum_prod_type]
      simp only [ha, sum_const, card_univ, smul_eq_mul]
      exact Nat.mul_comm _ _

end Slice
