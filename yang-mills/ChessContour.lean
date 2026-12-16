import ChessGrid

/-! In a square with opposite labels on its horizontal boundaries, mixed
cells connect the two vertical boundaries. Any separating coloring would
force zero horizontal change of the vertical flux, contrary to the
boundary values. Counting initial segments gives a uniform family. -/
noncomputable section
namespace Chess
open Finset
open scoped Classical

variable {n : ℕ}

private def vertices (p : Grid n) : Finset (Grid (n+1)) :=
  {(p.1.castSucc,p.2.castSucc), (p.1.succ,p.2.castSucc),
   (p.1.castSucc,p.2.succ), (p.1.succ,p.2.succ)}

private theorem coords {p : Grid n} {q : Grid (n+1)} (hq : q ∈ vertices p) :
    (q.1.val = p.1.val ∨ q.1.val = p.1.val + 1) ∧
    (q.2.val = p.2.val ∨ q.2.val = p.2.val + 1) := by
  simp only [vertices,mem_insert,mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp

private theorem adjacent (p : Grid n) :
    (univ.filter (fun q : Grid n => ∃ e ∈ vertices p, e ∈ vertices q)).card ≤ 9 := by
  let encode (q : Grid n) := (q.1.val,q.2.val)
  have hi : Function.Injective encode := by
    intro a b he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  let near (j : ℕ) : Finset ℕ := {j-1,j,j+1}
  have hc (j) : (near j).card ≤ 3 := card_le_three
  rw [← card_image_of_injective _ hi]
  have hb : ((near p.1.val) ×ˢ (near p.2.val)).card ≤ 9 := by
    rw [card_product]
    exact Nat.mul_le_mul (hc _) (hc _)
  refine (card_le_card ?_).trans hb
  intro a ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
  obtain ⟨e,he,he'⟩ := (mem_filter.mp hq).2
  have := coords he
  have := coords he'
  simp only [encode,mem_product,near,mem_insert,mem_singleton]
  omega

private theorem telescope (f : Fin (n+1) → ℤ) :
    (∑ j : Fin n, (f j.succ - f j.castSucc)) = f (Fin.last n) - f 0 := by
  have he := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [sum_sub_distrib]
  omega

private def current (v : Grid (n+1) → Bool) (P : Grid (n+1) → Prop)
    (a b : Grid (n+1)) : ℤ := if P a then (if v b then 1 else 0) - (if v a then 1 else 0) else 0

private theorem balance (v : Grid (n+1) → Bool) (P : Grid (n+1) → Prop)
    (j k : Fin n) (h : mixedCell v (j,k) →
      (∀ e ∈ vertices (j,k), P e) ∨ (∀ e ∈ vertices (j,k), ¬ P e)) :
    current v P (j.succ,k.castSucc) (j.succ,k.succ) -
      current v P (j.castSucc,k.castSucc) (j.castSucc,k.succ) =
    current v P (j.castSucc,k.succ) (j.succ,k.succ) -
      current v P (j.castSucc,k.castSucc) (j.succ,k.castSucc) := by
  by_cases hm : mixedCell v (j,k)
  · rcases h hm with hh | hh
    · simp only [current,if_pos (hh (j.succ,k.castSucc) (by simp [vertices])),
        if_pos (hh (j.castSucc,k.castSucc) (by simp [vertices])),
        if_pos (hh (j.castSucc,k.succ) (by simp [vertices]))]
      abel
    · simp only [current,if_neg (hh (j.succ,k.castSucc) (by simp [vertices])),
        if_neg (hh (j.castSucc,k.castSucc) (by simp [vertices])),
        if_neg (hh (j.castSucc,k.succ) (by simp [vertices]))]
  simp only [mixedCell,not_not] at hm
  simp [current,← hm.1,← hm.2.1,← hm.2.2]

private theorem connects (v : Grid (n+1) → Bool) (hb : ∀ j, v (j,0) = false)
    (ht : ∀ j, v (j,Fin.last n) = true) :
    ¬ Bond.Separates vertices (fun q : Grid (n+1) => q.1 = Fin.last n)
      (fun q => q.1 = 0) (univ.filter (mixedCell v)) := by
  rintro ⟨P,hR,hL,hs⟩
  let vertical (j : Fin (n+1)) (k : Fin n) := current v P (j,k.castSucc) (j,k.succ)
  let horizontal (j : Fin n) (k : Fin (n+1)) := current v P (j.castSucc,k) (j.succ,k)
  let flux (j : Fin (n+1)) := ∑ k, vertical j k
  have same (j : Fin n) : flux j.succ - flux j.castSucc = 0 := by
    unfold flux
    rw [← sum_sub_distrib]
    calc
      _ = ∑ k : Fin n, (horizontal j k.succ - horizontal j k.castSucc) := by
        exact sum_congr rfl fun k _ => balance v P j k fun hm =>
          hs (j,k) (mem_filter.mpr ⟨mem_univ _,hm⟩)
      _ = horizontal j (Fin.last n) - horizontal j 0 := telescope _
      _ = 0 := by simp [horizontal,current,hb,ht]
  have h0 : flux 0 = 0 := by
    have hl (k : Fin (n+1)) : ¬ P (0,k) := hL _ rfl
    simp [flux, vertical, current, hl]
  have h1 : flux (Fin.last n) = 1 := by
    have hr (k : Fin (n+1)) : P (Fin.last n,k) := hR _ rfl
    simp only [flux,vertical,current,if_pos (hr _)]
    refine (telescope (fun k => if v (Fin.last n,k) then 1 else 0)).trans ?_
    simp [hb,ht]
  have h := telescope flux
  simp only [same,sum_const_zero,h0,h1] at h
  omega

theorem contours_nine (n : ℕ) (hn : 1 ≤ n) :
    ∃ R : Finset (Finset (Grid n)), R.card ≤ n^2 * 9^n ∧
    (∀ r ∈ R, r.card = n) ∧ ∀ v : Grid (n+1) → Bool,
      (∀ j, v (j,0) = false) → (∀ j, v (j,Fin.last n) = true) →
      ∃ r ∈ R, ∀ p ∈ r, mixedCell v p := by
  have hstep (p : Grid n) (e) (he : e ∈ vertices p) (f) (hf : f ∈ vertices p) :
      e.1.val ≤ f.1.val + 1 := by
    have := (coords he).1
    have := (coords hf).1
    omega
  obtain ⟨R,hR,hr,hs⟩ := Bond.paths vertices
    (fun q : Grid (n+1) => q.1 = Fin.last n) (fun q => q.1 = 0)
    (fun q => q.1.val) 9 n hn (fun _ h => by simp [h]) (fun _ h => by simp [h])
    hstep adjacent
  refine ⟨R,by simpa [Grid,sq] using hR,hr,?_⟩
  intro v hb ht
  obtain ⟨r,hrr,hsub⟩ := hs _ (connects v hb ht)
  exact ⟨r,hrr,fun _ hp => (mem_filter.mp (hsub hp)).2⟩

theorem contours (n : ℕ) (hn : 1 ≤ n) :
    ∃ R : Finset (Finset (Grid n)), R.card ≤ n^2 * 16^n ∧
    (∀ r ∈ R, r.card = n) ∧ ∀ v : Grid (n+1) → Bool,
      (∀ j, v (j,0) = false) → (∀ j, v (j,Fin.last n) = true) →
      ∃ r ∈ R, ∀ p ∈ r, mixedCell v p := by
  obtain ⟨R,hR,hr,hs⟩ := contours_nine n hn
  exact ⟨R,hR.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)),hr,hs⟩

end Chess
