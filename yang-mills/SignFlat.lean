import SignBase

/-!
A flat sign field is a gradient plus one constant on each of four seams.
We clear interior edges one coordinate at a time. Recording the potential
at the origin accounts for the one redundant additive constant.
-/
noncomputable section
namespace Signs
open YangMills (Axis)
open Rect (Site Size)
open scoped Classical WilsonCut

variable {l : Size}

private def inside (x : Site l) (i : Axis) : Prop := (x i).val + 1 < (l i).val

private def grad (f : Site l → ZMod 2) : Links l :=
  fun e => f (e.1 + Pi.single e.2 1) - f e.1

private def seam (l : Size) (w : Axis → ZMod 2) : Links l :=
  fun e => if inside e.1 e.2 then 0 else w e.2

private lemma square {a : Links l} (ha : flux l a = 0) (x : Site l) (i j : Axis) :
    a (x,i) + a (x + Pi.single i 1,j) = a (x + Pi.single j 1,i) + a (x,j) := by
  have h (u v : Axis) (huv : u < v) :
      a (x,u) + a (x + Pi.single u 1,v) = a (x + Pi.single v 1,u) + a (x,v) := by
    have hh := congrFun ha (x, ⟨(u,v),huv⟩)
    change curl a x u v = 0 at hh
    rw [curl, ← sub_add_eq_sub_sub] at hh
    exact sub_eq_zero.mp hh
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact h i j hij
  · exact add_comm _ _
  · rw [add_comm, add_comm (a (x + Pi.single j 1,i))]
    exact (h j i hji).symm

private lemma grad_flat (f : Site l → ZMod 2) : flux l (grad f) = 0 := by
  funext p
  obtain ⟨x,⟨⟨i,j⟩,_⟩⟩ := p
  change curl (grad f) x i j = 0
  simp only [curl, grad, add_right_comm x (Pi.single i 1) (Pi.single j 1)]
  abel

private lemma seam_flat (l : Size) (w : Axis → ZMod 2) : flux l (seam l w) = 0 := by
  funext p
  obtain ⟨x,⟨⟨i,j⟩,hij⟩⟩ := p
  change curl (seam l w) x i j = 0
  have hn : i ≠ j := ne_of_lt hij
  have shift (u v : Axis) (h : u ≠ v) :
      seam l w (x + Pi.single v 1,u) = seam l w (x,u) := by
    have hv : inside (x + Pi.single v 1) u ↔ inside x u := by simp [inside,h]
    by_cases hx : inside x u <;> simp [seam,hv,hx]
  rw [curl, shift i j hn, shift j i hn.symm]
  abel

private lemma advance (x : Site l) {i : Axis} (h : inside x i) :
    ((x + Pi.single i 1 : Site l) i).val = (x i).val + 1 := by
  rw [Pi.add_apply, Pi.single_eq_same, ← ZMod.natCast_zmod_val (x i), ← Nat.cast_add_one]
  exact (ZMod.val_natCast_of_lt h).trans (by rw [ZMod.natCast_zmod_val])

private lemma update_shift (x : Site l) {i j : Axis} (h : i ≠ j) (b : ZMod (l i).val) :
    Function.update (x + Pi.single j 1) i b = Function.update x i b + Pi.single j 1 := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [h]
  · simp [hk]

private lemma update_advance (x : Site l) (i : Axis) (b : ZMod (l i).val) :
    Function.update (x + Pi.single i 1) i b = Function.update x i b := by
  funext k
  by_cases hk : k = i
  · subst k
    simp
  · simp [hk]

private def line (a : Links l) (i : Axis) (x : Site l) :=
  ∑ k ∈ Finset.range (x i).val, a (Function.update x i (k : ZMod (l i).val),i)

private lemma line_step (a : Links l) (x : Site l) {i : Axis} (h : inside x i) :
    grad (line a i) (x,i) = a (x,i) := by
  simp only [grad, line, advance x h, Finset.sum_range_succ, update_advance,
    ZMod.natCast_zmod_val, Function.update_eq_self, add_sub_cancel_left]

private lemma line_transverse {a : Links l} (ha : flux l a = 0) {i j : Axis} (hne : i ≠ j)
    (hj : ∀ y, inside y j → a (y,j) = 0) (x : Site l) (hx : inside x j) :
    grad (line a i) (x,j) = 0 := by
  apply sub_eq_zero.mpr
  have he : (x + Pi.single j 1 : Site l) i = x i := by simp [hne]
  simp only [line, he, update_shift x hne]
  apply Finset.sum_congr rfl
  intro k _
  let y := Function.update x i (k : ZMod (l i).val)
  have hy : inside y j := by simpa [inside,y, Ne.symm hne] using hx
  have hy' : inside (y + Pi.single i 1) j := by simpa [inside, Ne.symm hne] using hy
  have h := square ha y i j
  rw [hj _ hy', hj _ hy, add_zero, add_zero] at h
  exact h.symm

private lemma clear_axes {a : Links l} (ha : flux l a = 0) (s : Finset Axis) :
    ∃ f : Site l → ZMod 2, ∀ i ∈ s, ∀ x, inside x i → (a - grad f) (x,i) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf⟩ := ih
    let b := a - grad f
    have hb : flux l b = 0 := by rw [show b = a - grad f from rfl, map_sub, ha, grad_flat, sub_zero]
    have hs : a - grad (f + line b i) = b - grad (line b i) := by
      funext e
      simp only [b, grad, Pi.add_apply, Pi.sub_apply]
      abel
    refine ⟨f + line b i, ?_⟩
    rw [hs]
    intro j hj x hx
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Pi.sub_apply, line_step b x hx, sub_self]
    · have hn : i ≠ j := fun h => hi (h.symm ▸ hj)
      rw [Pi.sub_apply, line_transverse hb hn (hf j hj) x hx, sub_zero]
      exact hf j hj x hx

/-- Axis segments that stop before the seam connect every site to zero. -/
private lemma along_interior (f : Site l → ZMod 2)
    (h : ∀ (x : Site l) (i : Axis), inside x i → f (x + Pi.single i 1) = f x)
    (x : Site l) : f x = f 0 := by
  have path (y : Site l) (i : Axis) (n : ℕ) (hn : n < (l i).val) :
      f (Function.update y i (n : ZMod (l i).val)) = f (Function.update y i 0) := by
    induction n with
    | zero => simp
    | succ k ih =>
      let u := Function.update y i (k : ZMod (l i).val)
      have hk : k < (l i).val := by omega
      have hu : inside u i := by
        rw [inside, show u i = _ from Function.update_self .., ZMod.val_natCast_of_lt hk]
        exact hn
      have he : Function.update y i ((k+1 : ℕ) : ZMod (l i).val) = u + Pi.single i 1 := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [u]
        · simp [hj,u]
      rw [he, h u i hu]
      exact ih hk
  have reset (y : Site l) (i : Axis) : f y = f (Function.update y i 0) := by
    simpa only [ZMod.natCast_zmod_val, Function.update_eq_self] using
      path y i (y i).val (y i).val_lt
  have all (s : Finset Axis) (y : Site l) (hy : ∀ j, j ∉ s → y j = 0) : f y = f 0 := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      have he : y = 0 := funext fun j => hy j (by simp)
      rw [he]
    | @insert i s _ ih =>
      rw [reset y i]
      apply ih
      intro j hj
      by_cases he : j = i
      · subst j
        simp
      · rw [Function.update_of_ne he]
        exact hy j (by simp [he,hj])
  exact all Finset.univ x (by simp)

/-- The last coordinate value in direction i. -/
private def endAt (l : Size) (i : Axis) : ZMod (l i).val := (((l i).val - 1 : ℕ) : ZMod _)

private lemma end_val (l : Size) (i : Axis) : (endAt l i).val = (l i).val - 1 :=
  ZMod.val_natCast_of_lt (Nat.sub_lt (l i).property one_pos)

private lemma residual {b : Links l} (hb : flux l b = 0)
    (hi : ∀ i x, inside x i → b (x,i) = 0) : ∃ w, b = seam l w := by
  let atEnd (i : Axis) (x : Site l) := b (Function.update x i (endAt l i),i)
  have fixed (i : Axis) (x : Site l) : atEnd i x = atEnd i 0 := by
    apply along_interior
    intro y j hy
    by_cases h : i = j
    · subst j
      exact congrArg (fun z => b (z,i)) (update_advance y i _)
    · let u := Function.update y i (endAt l i)
      have hu : inside u j := by simpa [inside,u, Ne.symm h] using hy
      have hu' : inside (u + Pi.single i 1) j := by simpa [inside,Ne.symm h] using hu
      have he := square hb u i j
      rw [hi j _ hu', hi j _ hu, add_zero, add_zero] at he
      unfold atEnd
      rw [update_shift y h]
      exact he.symm
  refine ⟨fun i => atEnd i 0, ?_⟩
  funext e
  obtain ⟨x,i⟩ := e
  by_cases hx : inside x i
  · exact (hi i x hx).trans (if_pos hx).symm
  · have hv : endAt l i = x i := by
      apply ZMod.val_injective
      rw [end_val]
      unfold inside at hx
      have := (x i).val_lt
      omega
    have he := fixed i x
    change b (Function.update x i (endAt l i),i) = atEnd i 0 at he
    rw [hv, Function.update_eq_self] at he
    exact he.trans (if_neg hx).symm

private def recordField (l : Size) :
    ((Site l → ZMod 2) × (Axis → ZMod 2)) → (flux l).ker × ZMod 2 :=
  fun u => (⟨grad u.1 + seam l u.2, by
    rw [AddMonoidHom.mem_ker, map_add, grad_flat, seam_flat, zero_add]⟩,u.1 0)

private lemma record_injective (l : Size) : Function.Injective (recordField l) := by
  rintro ⟨f,w⟩ ⟨g,v⟩ h
  have he : grad f + seam l w = grad g + seam l v :=
    congrArg (fun u => u.1.val) h
  have h0 : f 0 = g 0 := congrArg Prod.snd h
  have hf : f = g := by
    funext x
    have same := along_interior (l := l) (fun y => f y - g y)
    have step (y : Site l) (i : Axis) (hy : inside y i) :
        f (y + Pi.single i 1) - g (y + Pi.single i 1) = f y - g y := by
      have eq := congrFun he (y,i)
      simp only [Pi.add_apply, grad, seam, hy, if_true, add_zero] at eq
      rw [sub_eq_iff_eq_add.mp eq]
      abel
    have h' := same step x
    rw [h0,sub_self] at h'
    exact sub_eq_zero.mp h'
  subst g
  have hs := add_left_cancel he
  have hw : w = v := by
    funext i
    let u := Function.update (0 : Site l) i (endAt l i)
    have hn : ¬ inside u i := by
      simp only [inside,u,Function.update_self,end_val]
      have := (l i).property
      omega
    have hh := congrFun hs (u,i)
    simpa only [seam,hn,if_false] using hh
  rw [hw]

private lemma record_surjective (l : Size) : Function.Surjective (recordField l) := by
  rintro ⟨⟨a,ha⟩,z⟩
  change flux l a = 0 at ha
  obtain ⟨f,hf⟩ := clear_axes ha Finset.univ
  have hb : flux l (a - grad f) = 0 := by rw [map_sub,ha,grad_flat,sub_zero]
  obtain ⟨w,hw⟩ := residual hb (fun i => hf i (Finset.mem_univ _))
  let g (x : Site l) := f x - f 0 + z
  have hg : grad g = grad f := by
    funext e
    simp only [grad,g]
    abel
  refine ⟨(g,w),Prod.ext (Subtype.ext ?_) ?_⟩
  · change grad g + seam l w = a
    rw [hg,← hw,add_sub_cancel]
  · change g 0 = z
    simp [g]

theorem flat_count (l : Rect.Size) :
    Nat.card (flux l).ker = 2^(Fintype.card (Rect.Site l) + 3) := by
  have h := Nat.card_congr (Equiv.ofBijective (recordField l)
    ⟨record_injective l,record_surjective l⟩)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := Site l), show Nat.card Axis = 4 by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_fin 4] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  rw [← h, pow_add]
  ring

end Signs
