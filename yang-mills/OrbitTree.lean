import OrbitBase

/-! Choose an incoming edge at each nonroot site, preferring spatial
directions. Its tail has strictly lower height, so gauge values can
be assigned in increasing order of height. -/
noncomputable section
namespace Orbit
open YangMills (Axis timeAxis)
open Finset
open scoped Classical

variable {l : Rect.Size}

private def height (x : Rect.Site l) : ℕ := ∑ a, (x a).val

private def displaced (x : Rect.Site l) : Prop :=
  ∃ a, a ≠ timeAxis ∧ x a ≠ 0

private def direction (x : Rect.Site l) : Axis :=
  if hx : displaced x then Classical.choose hx else timeAxis

private theorem direction_spec (x : Rect.Site l) (hx : displaced x) :
    direction x ≠ timeAxis ∧ x (direction x) ≠ 0 := by
  unfold direction
  rw [dif_pos hx]
  exact Classical.choose_spec hx

private def incoming (x : Rect.Site l) : Rect.Edge l :=
  (x - Pi.single (direction x) 1, direction x)

private theorem tip_incoming (x : Rect.Site l) : tip (incoming x) = x :=
  sub_add_cancel _ _

private theorem descent (x : Rect.Site l) (hx : x (direction x) ≠ 0) :
    height (incoming x).1 < height x := by
  let a := direction x
  have ha : 0 < (x a).val := ZMod.val_pos.mpr hx
  have hv : ((x a) - 1).val < (x a).val := by
    have h1 : (1 : ZMod (l a).val).val = 1 := by
      have hl : 1 < (l a).val := lt_of_le_of_lt ha (x a).val_lt
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hl]
    rw [ZMod.val_sub (h1.le.trans ha), h1]
    exact Nat.sub_lt ha one_pos
  have hs : ((incoming x).1 a).val < (x a).val := by
    change ((x - Pi.single a 1 : Rect.Site l) a).val < (x a).val
    rw [Pi.sub_apply, Pi.single_eq_same]
    exact hv
  unfold height
  refine sum_lt_sum ?_ ⟨a,mem_univ _,hs⟩
  intro b _
  by_cases hb : b = a
  · exact hb ▸ hs.le
  change ((x - Pi.single a 1 : Rect.Site l) b).val ≤ (x b).val
  simp [hb]

private theorem fix_incoming (S : Finset (Rect.Site l)) (hs : ∀ x ∈ S, x (direction x) ≠ 0) :
    Fixable (S.image incoming) := by
  intro X _ U
  have construct (n : ℕ) : ∃ σ : Rect.Site l → X, ∀ x ∈ S, height x < n →
      σ x = σ (incoming x).1 * U (incoming x) := by
    induction n with
    | zero => exact ⟨fun _ => 1, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨σ,hσ⟩ := ih
      let τ (x : Rect.Site l) :=
        if height x = n then σ (incoming x).1 * U (incoming x) else σ x
      refine ⟨τ, fun x hx h => ?_⟩
      have hl : height (incoming x).1 < n :=
        (descent x (hs x hx)).trans_le (Nat.le_of_lt_succ h)
      unfold τ
      rw [if_neg hl.ne]
      by_cases he : height x = n
      · rw [if_pos he]
      rw [if_neg he, hσ x hx (by omega)]
  obtain ⟨σ,hσ⟩ := construct (S.sup height + 1)
  refine ⟨σ, fun e he => ?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  rw [act, tip_incoming, hσ x hx (Nat.lt_succ_of_le (le_sup (f := height) hx)),
    mul_inv_cancel]

/-- A forest with the specified nonzero sites as the tips of its edges. -/
theorem forest (S : Finset (Rect.Site l)) (hn : 0 ∉ S) :
    ∃ T : Finset (Rect.Edge l), Fixable T ∧ T.card = S.card ∧ T.image tip = S := by
  have hs (x : Rect.Site l) (hx : x ∈ S) : x (direction x) ≠ 0 := by
    by_cases hd : displaced x
    · exact (direction_spec x hd).2
    rw [direction, dif_neg hd]
    intro ht
    apply hn
    have he : x = 0 := by
      funext a
      by_cases ha : a = timeAxis
      · subst a
        exact ht
      exact by_contra fun h' => hd ⟨a,ha,h'⟩
    exact he ▸ hx
  have hi : Function.Injective (incoming (l:=l)) :=
    Function.LeftInverse.injective tip_incoming
  refine ⟨S.image incoming, fix_incoming S hs, card_image_of_injective S hi, ?_⟩
  rw [image_image, show tip ∘ (incoming (l:=l)) = id from funext tip_incoming, image_id]

theorem tree (h : ℕ+) (i : Fin 4) :
    ∃ T ⊆ Slice.boundary h i, Fixable T ∧
      3 * (T.card + 1) = (Slice.boundary h i).card := by
  let l := Slice.shape h i
  let S : Finset (Rect.Site l) := univ.filter (fun x => (x timeAxis).val = h.val)
  let D : Finset Axis := univ.filter (· ≠ timeAxis)
  let o : Rect.Site l := Pi.single timeAxis (h.val : ZMod (l timeAxis).val)
  have ho : (o timeAxis).val = h.val := by
    have hl : (l timeAxis).val = 4*h.val := Slice.shape_time h i
    unfold o
    rw [Pi.single_eq_same, ZMod.val_natCast_of_lt]
    rw [hl]
    exact lt_mul_of_one_lt_left h.property (by decide : 1 < (4:ℕ))
  have hs : o ∈ S := mem_filter.mpr ⟨mem_univ _,ho⟩
  have he : Slice.boundary h i = S ×ˢ D := by
    ext e
    simp [Slice.mem_boundary, Rect.atSlice, S, D]
  have hd (x : Rect.Site l) (hx : x ∈ S.erase o) : displaced x := by
    obtain ⟨hne,hx'⟩ := mem_erase.mp hx
    by_contra hn
    apply hne
    funext a
    by_cases ha : a = timeAxis
    · subst a
      exact ZMod.val_injective _ ((mem_filter.mp hx').2.trans ho.symm)
    have hz : x a = 0 := by_contra fun h' => hn ⟨a,ha,h'⟩
    simp [o, ha, hz]
  refine ⟨(S.erase o).image incoming, ?_,
    fix_incoming _ (fun x hx => (direction_spec x (hd x hx)).2), ?_⟩
  · intro e hmem
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
    have ha := (direction_spec x (hd x hx)).1
    have ht := (mem_filter.mp (mem_erase.mp hx).2).2
    rw [Slice.mem_boundary]
    exact ⟨by simpa [incoming,Ne.symm ha] using ht,ha⟩
  · have hinj : Function.Injective (incoming (l:=l)) :=
      Function.LeftInverse.injective tip_incoming
    have hc : D.card = 3 := by decide
    rw [card_image_of_injective _ hinj, card_erase_add_one hs, he, card_product, hc, Nat.mul_comm]

end Orbit
