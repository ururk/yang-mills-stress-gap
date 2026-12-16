import ChessBase

/-! Starting at a marked origin, successive copies and one-step translations
grow the marked interval along each axis. The same operations preserve
maximizers of any function satisfying the two reflection bounds. -/
noncomputable section
namespace Chess
open YangMills (Axis)
open scoped Classical

private theorem previous {m : ℕ} [NeZero m] (hm : Even m) (t : ZMod m)
    {k : ℕ} (ht : t.val < k + 2) :
    (if (t-1).val < m/2 then t-1 else -(t-1)-1).val < k+1 := by
  obtain ⟨j,hj⟩ := hm
  have hp : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  by_cases hz : t.val = 0
  · have hs : (-1 : ZMod m).val = m-1 := by simpa using Rect.shifted_val (0 : ZMod m)
    rw [(ZMod.val_eq_zero _).mp hz, zero_sub, if_neg (by rw [hs]; omega)]
    simp
  have hv := ZMod.val_one'' (show m ≠ 1 by omega)
  have he := ZMod.val_sub (show (1 : ZMod m).val ≤ t.val by omega)
  split
  · omega
  · rw [Rect.shifted_val]
    omega

variable {l : Rect.Size}

/-- The source site after a positive-half copy followed by a translation. -/
private def source (a : Axis) (x : Rect.Site l) : Rect.Site l :=
  let y := x - Pi.single a 1
  if side a y then y else reverse a y

private theorem source_at (a : Axis) (x : Rect.Site l) (ha : Even (l a).val)
    {k : ℕ} (hx : (x a).val < k+2) : (source a x a).val < k+1 := by
  simpa only [source, side, ite_apply, reverse, Pi.sub_apply, Pi.single_eq_same,
    Function.update_self] using previous ha (x a) hx

private theorem source_off (a : Axis) (x : Rect.Site l) (i : Axis) (hi : i ≠ a) :
    source a x i = x i := by
  simp [source, ite_apply, reverse, hi]

private theorem extend_axis (P : Pattern l → Prop)
    (hs : ∀ v s, P s → P (shift v s)) (hc : ∀ a s, P s → P (copy a true s))
    (a : Axis) (ha : Even (l a).val) (S : Finset Axis)
    (h : ∃ s, P s ∧ ∀ x : Rect.Site l, (∀ i ∉ S, x i = 0) → s x = true) :
    ∃ s, P s ∧ ∀ x : Rect.Site l, (∀ i ∉ insert a S, x i = 0) → s x = true := by
  have grow (k : ℕ) : ∃ s, P s ∧ ∀ x : Rect.Site l,
      (∀ i ∉ insert a S, x i = 0) → (x a).val < k+1 → s x = true := by
    induction k with
    | zero =>
      obtain ⟨s,hp,ht⟩ := h
      refine ⟨s,hp,fun x hx hk => ht x ?_⟩
      intro i hi
      by_cases he : i = a
      · subst i
        exact (ZMod.val_eq_zero _).mp (by omega)
      exact hx i (by simp [he,hi])
    | succ k ih =>
      obtain ⟨s,hp,ht⟩ := ih
      refine ⟨shift (-(Pi.single a 1)) (copy a true s),hs _ _ (hc a s hp),?_⟩
      intro x hx hk
      have he : shift (-(Pi.single a 1)) (copy a true s) x = s (source a x) := by
        simp only [shift, copy, source, sub_eq_add_neg, decide_eq_true_eq, apply_ite s]
      rw [he]
      refine ht _ ?_ (source_at a x ha hk)
      intro i hi
      rw [source_off a x i (fun he => hi (he.symm ▸ Finset.mem_insert_self _ _))]
      exact hx i hi
  obtain ⟨s,hp,ht⟩ := grow (l a).val
  exact ⟨s,hp,fun x hx => ht x hx (Nat.lt_succ_of_lt (x a).val_lt)⟩

private theorem fill (hl : ∀ a, Even (l a).val) (P : Pattern l → Prop)
    (hs : ∀ v s, P s → P (shift v s)) (hc : ∀ a s, P s → P (copy a true s))
    (h : ∃ s, P s ∧ s 0 = true) : P (fun _ => true) := by
  have box (S : Finset Axis) :
      ∃ s, P s ∧ ∀ x : Rect.Site l, (∀ i ∉ S, x i = 0) → s x = true := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨s,hp,ht⟩ := h
      refine ⟨s,hp,fun x hx => ?_⟩
      rw [show x = 0 from funext fun i => hx i (Finset.notMem_empty _)]
      exact ht
    | @insert a S _ ih => exact extend_axis P hs hc a (hl a) S ih
  obtain ⟨s,hp,ht⟩ := box Finset.univ
  have he : s = fun _ => true := funext fun x => ht x (by simp)
  exact he ▸ hp

theorem spread (hl : ∀ a, Even (l a).val) (f : Pattern l → ℝ)
    (hs : ∀ v s, f (shift v s) = f s)
    (hc : ∀ a s, 2 * f s ≤ f (copy a true s) + f (copy a false s))
    (h0 : f (fun _ => false) ≤ 0) (h1 : f (fun _ => true) ≤ 0) (s : Pattern l) :
    f s ≤ 0 := by
  obtain ⟨u,_,hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hu (t) : f t ≤ f u := hm t (Finset.mem_univ _)
  refine (hu s).trans ?_
  by_cases h : ∃ x, u x = true
  · obtain ⟨x,hx⟩ := h
    have he : f (fun _ => true) = f u := by
      apply fill hl (fun t => f t = f u)
      · exact fun v t ht => (hs v t).trans ht
      · intro a t ht
        exact le_antisymm (hu _) (by linarith only [ht,hc a t,hu (copy a false t)])
      · exact ⟨shift x u,hs x u,by simpa [shift] using hx⟩
    exact he ▸ h1
  push Not at h
  have he : u = fun _ => false := funext fun x => by simpa using h x
  exact he.symm ▸ h0

end Chess
