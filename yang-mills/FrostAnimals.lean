import BondGeometry

/-! Count connected plaquette sets by walks with repeated vertices.
An added plaquette costs two steps of a detour from its neighbor. -/
noncomputable section
namespace Frost
open Finset
open scoped Classical WilsonCut

variable {l : Rect.Size}

def touching (p q : Seam.Face l) : Prop := ∃ e ∈ Bond.support p, e ∈ Bond.support q

inductive Cluster : Finset (Seam.Face l) → Prop
  | start (p : Seam.Face l) : Cluster {p}
  | step {s : Finset (Seam.Face l)} {p q : Seam.Face l} (h : Cluster s)
      (hp : p ∈ s) (ht : touching p q) (hq : q ∉ s) : Cluster (insert q s)

theorem Cluster.initial {s : Finset (Seam.Face l)} (hs : Cluster s)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ s.card) :
    ∃ t ⊆ s, Cluster t ∧ t.card = n := by
  induction hs with
  | start p =>
    exact ⟨{p},le_refl _,.start p,by rw [card_singleton] at hn' ⊢; omega⟩
  | @step s p q h hp ht hq ih =>
    rcases hn'.eq_or_lt with he|he
    · exact ⟨_,le_refl _,.step h hp ht hq,he.symm⟩
    rw [card_insert_of_notMem hq] at he
    obtain ⟨t,hts,htc,hcard⟩ := ih (Nat.le_of_lt_succ he)
    exact ⟨t,hts.trans (subset_insert _ _),htc,hcard⟩

private def neighbors (p : Seam.Face l) :=
  univ.filter (fun q : Bond.Face l => ∃ e ∈ Bond.support p, e ∈ Bond.support q)

private theorem neighbors_card (p : Seam.Face l) : (neighbors p).card ≤ 24 :=
  Bond.degree_sharp p

private def bags : ℕ → Seam.Face l → Finset (Finset (Seam.Face l)) :=
  Nat.rec (motive := fun _ => Seam.Face l → Finset (Finset (Seam.Face l))) (fun p => {{p}})
    (fun _ prev p => (neighbors p).biUnion fun q => (prev q).image (insert p))

private theorem bags_zero (p : Seam.Face l) : bags 0 p = {{p}} := rfl

private theorem bags_succ (n : ℕ) (p : Seam.Face l) :
    bags (n+1) p = (neighbors p).biUnion fun q => (bags n q).image (insert p) := rfl

private theorem bags_card (n : ℕ) (p : Seam.Face l) : (bags n p).card ≤ 24^n := by
  induction n generalizing p with
  | zero => simp [bags_zero]
  | succ n ih =>
    rw [bags_succ,pow_succ']
    refine (card_biUnion_le_card_mul _ _ (24^n)
      (fun q _ => card_image_le.trans (ih q))).trans ?_
    exact Nat.mul_le_mul_right _ (neighbors_card p)

private theorem advance {n : ℕ} {p q : Seam.Face l} {s : Finset (Seam.Face l)}
    (ht : touching p q) (hs : s ∈ bags n q) : insert p s ∈ bags (n+1) p := by
  rw [bags_succ]
  exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,ht⟩,mem_image.mpr ⟨s,hs,rfl⟩⟩

private theorem detour {n : ℕ} {p q r : Seam.Face l} {s : Finset (Seam.Face l)}
    (hs : s ∈ bags n p) (hq : q ∈ s) (ht : touching q r) :
    insert r s ∈ bags (n+2) p := by
  have back : touching r q := by
    obtain ⟨e,hq',hr⟩ := ht
    exact ⟨e,hr,hq'⟩
  have loop {m : ℕ} {t : Finset (Seam.Face l)} (h : t ∈ bags m q) (hq' : q ∈ t) :
      insert r t ∈ bags (m+2) q := by
    have hh := advance ht (advance back h)
    rwa [insert_eq_of_mem (mem_insert_of_mem hq')] at hh
  induction n generalizing p s with
  | zero =>
    rw [bags_zero,mem_singleton] at hs
    subst s
    obtain rfl := mem_singleton.mp hq
    exact loop (by simp [bags_zero]) (mem_singleton_self _)
  | succ n ih =>
    by_cases he : q = p
    · subst p
      exact loop hs hq
    rw [bags_succ] at hs
    obtain ⟨p',hp',hh⟩ := mem_biUnion.mp hs
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hh
    rw [insert_comm]
    exact advance (mem_filter.mp hp').2 (ih ht' ((mem_insert.mp hq).resolve_left he))

private theorem tour {s : Finset (Seam.Face l)} (hs : Cluster s) :
    ∃ p, s ∈ bags (2*s.card) p := by
  induction hs with
  | start p =>
    have ht : touching p p := by
      have hp : (p.1,p.2.val.1) ∈ Bond.support p := by simp [Bond.support]
      exact ⟨_,hp,hp⟩
    have hh := detour (n:=0) (p:=p) (s:={p}) (by simp [bags_zero]) (mem_singleton_self _) ht
    exact ⟨p,by simpa using hh⟩
  | @step s p q h hp ht hq ih =>
    obtain ⟨r,hr⟩ := ih
    rw [card_insert_of_notMem hq,Nat.mul_succ]
    exact ⟨r,detour hr hp ht⟩

theorem animals (l : Rect.Size) (n : ℕ) (hn : 1 ≤ n) :
    ∃ R : Finset (Finset (Seam.Face l)),
      R.card ≤ Fintype.card (Seam.Face l) * (24^2)^n ∧
      (∀ t ∈ R, t.card = n) ∧
      ∀ s, Cluster s → n ≤ s.card → ∃ t ∈ R, t ⊆ s := by
  let R := (univ.biUnion (bags (l:=l) (2*n))).filter (fun t => t.card = n)
  refine ⟨R,?_,fun _ ht => (mem_filter.mp ht).2,?_⟩
  · refine (card_filter_le _ _).trans ?_
    exact (card_biUnion_le_card_mul _ _ (24^(2*n)) (fun p _ => bags_card (2*n) p)).trans_eq
      (by rw [card_univ,pow_mul])
  intro s hs hcard
  obtain ⟨t,hts,ht,he⟩ := hs.initial hn hcard
  obtain ⟨p,hp⟩ := tour ht
  rw [he] at hp
  exact ⟨t,mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,mem_univ _,hp⟩,he⟩,hts⟩

end Frost
