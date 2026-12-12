import ThermalRead
import ThermalTile

/-! The shared cut is the right boundary for one weight and the left
boundary for the next. Only temporal bonds are inverted. -/
noncomputable section
namespace WilsonStrip
open WilsonCut YangMills YangMills.Wilson Thermal
open scoped Classical
variable {g : GaugeGroup} {l : ℕ+} {H : ℕ} [NeZero H]

lemma shift_end {d : ℕ} (hl : l.val = 2*H*d) (i : Fin H)
    {e : Edge l} (he : atSlice d e) : front d i e = front d (i+1) (mirror e) := by
  obtain ⟨x,a⟩ := e
  obtain ⟨ht,ha⟩ : (x timeAxis).val = d ∧ a ≠ timeAxis := he
  have hx : x timeAxis = (d : ZMod l.val) := by rw [← ht, ZMod.natCast_zmod_val]
  simp only [front,mirror,ha,if_false,center_next d hl,Prod.mk.injEq,and_true]
  funext j
  by_cases h : j = timeAxis
  · subst j
    simp only [Pi.add_apply, timeMirror, if_true, Pi.single_eq_same, hx, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  simp [timeMirror,h]

lemma owned_negative {d : ℕ} {e : Edge l} (he : active d e) (hp : pos e) :
    owns d (mirror e) := by
  right
  obtain ⟨x,a⟩ := e
  unfold active at he
  unfold pos at hp
  dsimp only at he hp
  by_cases ht : a = timeAxis
  · have ha := he.resolve_right (fun h => h.2 ht)
    subst a
    simp only [mirror,if_true,Pi.sub_apply,Pi.single_eq_same,timeMirror,shifted_val]
    omega
  have hn : x timeAxis ≠ 0 := by intro h; rw [h,ZMod.val_zero] at hp; exact ht (hp.1.resolve_left (by omega))
  simp only [mirror,ht,if_false,timeMirror,if_true,ZMod.neg_val,if_neg hn]
  omega

lemma zero_slice {e : Edge l} (hz : atSlice 0 e) : ¬pos e ∧ mirror e = e := by
  obtain ⟨x,a⟩ := e
  obtain ⟨ht,ha⟩ : (x timeAxis).val = 0 ∧ a ≠ timeAxis := hz
  have hx : x timeAxis = 0 := (ZMod.val_eq_zero _).mp ht
  constructor
  · simp [pos,ht,ha]
  have he : timeMirror x = x := by
    funext j
    by_cases hj : j = timeAxis <;> simp [timeMirror,hj,hx]
  simp [mirror,ha,he]

variable (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d) (hH : 2 ≤ H) (z : Samples g l H)

omit [NeZero H] in
include hH in
lemma positive_of_active {e : Edge l} (he : active d e) (hz : ¬atSlice 0 e)
    (hl : l.val = 2*H*d) (hd : 0 < d) : pos e := by
  have hl' : 4*d ≤ l.val := by rw [hl]; exact Nat.mul_le_mul_right _ (by omega)
  unfold pos
  unfold active at he
  unfold atSlice at hz
  by_cases ht : e.2 = timeAxis
  · exact ⟨.inr ht, by omega⟩
  exact ⟨.inl (Nat.pos_of_ne_zero (fun h => hz ⟨h,ht⟩)), by omega⟩

include hH in
theorem left_half (i : Fin H) (e : Edge l) (he : active d e) :
    timeMirrorLinks (view d i (assemble d hd hl z)) e =
      part d (z.2.1 i) (z.1 i) (z.2.2.1 i) e := by
  have ev : Even l.val := by rw [hl]; exact (even_two.mul_right _).mul_right _
  by_cases hz : atSlice 0 e
  · obtain ⟨hp,hm⟩ := zero_slice hz
    have ho : owns d e := .inl (by rw [hz.1]; exact hd)
    rw [fixed ev _ _ hp (hm.symm ▸ hp)]
    change assemble d hd hl z (front d i e) = _
    rw [read d hd hl z i e ho]
    simp [part,hz,hm,hp]
  have hp := positive_of_active d hH he hz hl hd
  have hd' := disjoint ev e hp
  have he' := read d hd hl z i (mirror e) (owned_negative he hp)
  have hm := mirror_involutive l e
  rw [hm, if_neg hd', if_pos hp] at he'
  change view d i (assemble d hd hl z) (mirror e) = _ at he'
  by_cases hx : atSlice d e
  · rw [if_pos hx] at he'
    rw [mirror_time]
    simp only [hx.2,if_false,he',part,hz,hx,if_true]
  rw [if_neg hx] at he'
  rw [mirror_eq_of he',mirrorLinks_involutive g l]
  simp [part,hz,hx]

include hH in
theorem right_half (i : Fin H) (e : Edge l) (he : active d e) :
    view d i (assemble d hd hl z) e =
      part d (z.2.1 i) (z.1 (i+1)) (z.2.2.2 i) e := by
  change assemble d hd hl z (front d i e) = _
  by_cases hz : atSlice 0 e
  · obtain ⟨hp,hm⟩ := zero_slice hz
    rw [read d hd hl z i e (.inl (by rw [hz.1]; exact hd))]
    simp [part,hz,hm,hp]
  have hp := positive_of_active d hH he hz hl hd
  by_cases hx : atSlice d e
  · have h := left_half d hd hl hH z (i+1) e he
    rw [mirror_time] at h
    simp only [hx.2, if_false,part,hz,hx,if_true] at h
    rw [shift_end hl i hx]
    simp only [part,hz,hx,if_false,if_true]
    exact h
  have ho : owns d e := .inl (he.resolve_right hx)
  rw [read d hd hl z i e ho]
  simp [hp,part,hx,hz]

end WilsonStrip
