import BondBase

/-! A set of faces connecting separated levels contains a simple chain
of at least the level distance. Count its initial segments by the number
of choices of an adjacent face at each step. -/
noncomputable section
namespace Bond
open Finset
open scoped Classical

variable {E I : Type} [DecidableEq I]

/-- The last face and set of visited faces of a simple chain from A. -/
private inductive Chain (links : I → Finset E) (A : E → Prop) : I → Finset I → Prop
  | start {i : I} {e : E} (ha : A e) (he : e ∈ links i) : Chain links A i {i}
  | step {i j : I} {r : Finset I} {e : E} (h : Chain links A i r)
      (hi : e ∈ links i) (hj : e ∈ links j) (hf : j ∉ r) : Chain links A j (insert j r)

section
variable {links : I → Finset E} {A : E → Prop} {i : I} {r : Finset I}

private theorem Chain.visited (h : Chain links A i r) :
    ∀ j ∈ r, ∃ t ⊆ r, Chain links A j t := by
  induction h with
  | @start i e ha he =>
    intro j hj
    obtain rfl := mem_singleton.mp hj
    exact ⟨_, le_refl _, .start ha he⟩
  | @step i j r e h hi hj hf ih =>
    intro p hp
    rcases mem_insert.mp hp with rfl | hp'
    · exact ⟨_, le_refl _, .step h hi hj hf⟩
    obtain ⟨t,ht,hc⟩ := ih p hp'
    exact ⟨t,ht.trans (subset_insert _ _),hc⟩

private theorem Chain.initial (h : Chain links A i r) {n : ℕ} (hn : 1 ≤ n) (hr : n ≤ r.card) :
    ∃ j, ∃ t ⊆ r, Chain links A j t ∧ t.card = n := by
  induction h with
  | @start i e ha he =>
    exact ⟨i,{i},le_refl _,.start ha he,by rw [card_singleton] at hr ⊢; omega⟩
  | @step i j r e h hi hj hf ih =>
    rcases hr.eq_or_lt with hq|hq
    · exact ⟨j,_,le_refl _,.step h hi hj hf,hq.symm⟩
    rw [card_insert_of_notMem hf] at hq
    obtain ⟨p,t,ht,hc,hcard⟩ := ih (Nat.le_of_lt_succ hq)
    exact ⟨p,t,ht.trans (subset_insert _ _),hc,hcard⟩

private theorem Chain.distance (h : Chain links A i r) (height : E → ℕ) {n : ℕ}
    (ha : ∀ e, A e → n ≤ height e)
    (hl : ∀ j, ∀ e ∈ links j, ∀ f ∈ links j, height e ≤ height f + 1) :
    ∀ f ∈ links i, n ≤ height f + r.card := by
  induction h with
  | @start i e hae he =>
    intro f hf
    rw [card_singleton]
    exact (ha e hae).trans (hl i e he f hf)
  | @step i j r e _ hi hj hf ih =>
    intro f hfj
    rw [card_insert_of_notMem hf]
    have := ih e hi
    have := hl j e hj f hfj
    omega

end

variable [Fintype I] [DecidableEq E]

private def neighbors (links : I → Finset E) (i : I) :=
  univ.filter (fun j => ∃ e ∈ links i, e ∈ links j)

/-- Enumerate backwards from the final face. Repetitions are removed
by retaining only the sets having the required cardinality. -/
private def bags (links : I → Finset E) : ℕ → I → Finset (Finset I) :=
  Nat.rec (motive := fun _ => I → Finset (Finset I)) (fun _ => {∅})
    (fun _ prev i => (neighbors links i).biUnion fun j =>
      (prev j).image (fun r => insert i r))

private theorem bags_zero (links : I → Finset E) (i : I) : bags links 0 i = {∅} := rfl

private theorem bags_succ (links : I → Finset E) (n : ℕ) (i : I) :
    bags links (n+1) i = (neighbors links i).biUnion fun j =>
      (bags links n j).image (fun r => insert i r) := rfl

private theorem bags_card (links : I → Finset E) {D : ℕ}
    (hd : ∀ i, (neighbors links i).card ≤ D) (n : ℕ) (i : I) :
    (bags links n i).card ≤ D^n := by
  induction n generalizing i with
  | zero => simp [bags_zero]
  | succ n ih =>
    rw [bags_succ,pow_succ']
    exact (card_biUnion_le_card_mul _ _ (D^n) (fun j _ => card_image_le.trans (ih j))).trans
      (Nat.mul_le_mul_right _ (hd i))

private theorem Chain.member {links : I → Finset E} {A : E → Prop} {i : I} {r : Finset I}
    (h : Chain links A i r) : r ∈ bags links r.card i := by
  induction h with
  | @start i e _ he =>
    rw [card_singleton,show 1 = 0+1 by rfl,bags_succ]
    refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e,he,he⟩,?_⟩
    simp [bags_zero]
  | @step i j r e _ hi hj hf ih =>
    rw [card_insert_of_notMem hf,bags_succ]
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e,hj,hi⟩,mem_image.mpr ⟨r,ih,rfl⟩⟩

theorem paths (links : I → Finset E) (A B : E → Prop) (height : E → ℕ) (D n : ℕ)
    (hn : 1 ≤ n) (ha : ∀ e, A e → n ≤ height e) (hb : ∀ e, B e → height e = 0)
    (hl : ∀ i, ∀ e ∈ links i, ∀ f ∈ links i, height e ≤ height f + 1)
    (hd : ∀ i, (univ.filter (fun j => ∃ e ∈ links i, e ∈ links j)).card ≤ D) :
    ∃ R : Finset (Finset I), R.card ≤ Fintype.card I * D^n ∧
      (∀ r ∈ R, r.card = n) ∧ ∀ s, ¬Separates links A B s → ∃ r ∈ R, r ⊆ s := by
  let R := (univ.biUnion (bags links n)).filter (fun r => r.card = n)
  refine ⟨R,?_,fun _ hr => (mem_filter.mp hr).2,?_⟩
  · refine (card_filter_le _ _).trans ?_
    exact (card_biUnion_le_card_mul _ _ (D^n) (fun i _ => bags_card links hd n i)).trans_eq
      (by rw [card_univ])
  intro s hs
  let P (e : E) := A e ∨ ∃ i, ∃ r ⊆ s, Chain links A i r ∧ e ∈ links i
  by_contra bad
  apply hs
  refine ⟨P,fun _ he => Or.inl he,?_,?_⟩
  · intro e he hP
    rcases hP with hA|⟨i,r,hr,hc,hi⟩
    · have := ha e hA
      rw [hb e he] at this
      omega
    have ht := hc.distance height ha hl e hi
    rw [hb e he,zero_add] at ht
    obtain ⟨j,t,htr,hj,hcard⟩ := hc.initial hn ht
    have hm := hj.member
    rw [hcard] at hm
    exact bad ⟨t,mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,hm⟩,hcard⟩,htr.trans hr⟩
  intro p hp
  by_cases h : ∃ e ∈ links p, P e
  · obtain ⟨e,he,hP⟩ := h
    left
    intro f hf
    right
    rcases hP with hA|⟨i,r,hr,hc,hi⟩
    · exact ⟨p,{p},singleton_subset_iff.mpr hp,.start hA he,hf⟩
    by_cases hpr : p ∈ r
    · obtain ⟨t,ht,hc'⟩ := hc.visited p hpr
      exact ⟨p,t,ht.trans hr,hc',hf⟩
    exact ⟨p,insert p r,insert_subset hp hr,.step hc hi he hpr,hf⟩
  exact Or.inr fun e he he' => h ⟨e,he,he'⟩

end Bond
