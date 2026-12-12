import RectAction
import ThermalPaste

noncomputable section
namespace Rect
open YangMills (Axis GaugeGroup Directions timeAxis)
open Thermal MeasureTheory
open scoped Classical WilsonCut Matrix.Norms.Frobenius

section
/-!
Assign each oriented lattice edge to one centered strip, taking the
left endpoint of the time interval and excluding its right endpoint.
-/
variable {l : Size} {H : ℕ} [NeZero H]

def center (l : Size) (d : ℕ) (i : Fin H) : Site l :=
  Pi.single timeAxis (((2*i.val)*d : ℕ) : ZMod (l timeAxis).val)

def back (d : ℕ) (i : Fin H) (e : Site l × Axis) : Site l × Axis :=
  (e.1 - center l d i, e.2)

def owns (d : ℕ) (e : Site l × Axis) : Prop :=
  (e.1 timeAxis).val < d ∨ (l timeAxis).val - d ≤ (e.1 timeAxis).val

theorem center_next (d : ℕ) (hl : (l timeAxis).val = 2*H*d) (i : Fin H) :
    center l d (i+1) = center l d i + Pi.single timeAxis ((2*d : ℕ) : ZMod (l timeAxis).val) := by
  funext a
  by_cases ha : a = timeAxis
  · subst a
    simp only [center, Pi.add_apply, Pi.single_eq_same]
    rw [← Nat.cast_add, show 2*i.val*d + 2*d = 2*(i.val+1)*d by ring]
    cases H with
    | zero => exact Fin.elim0 i
    | succ m =>
      rw [Fin.val_add_one]
      split
      · next h =>
        subst i
        rw [Fin.val_last, ← hl, ZMod.natCast_self]
        simp
      · rfl
  · simp [center, ha]

private lemma owns_shift {m d : ℕ} [NeZero m] (hd : 0 < d) (hm : 2*d ≤ m)
    (x : ZMod m) :
    (x.val < d ∨ m - d ≤ x.val) ↔ (x + d).val < 2*d := by
  have hv := ZMod.val_natCast_of_lt (show d < m by omega)
  have hx := x.val_lt
  by_cases h : x.val + (d : ZMod m).val < m
  · rw [ZMod.val_add_of_lt h]
    omega
  · rw [ZMod.val_add_of_le (le_of_not_gt h)]
    omega

private lemma block_iff {m b i : ℕ} [NeZero m] (hb : 0 < b) (hi : (i+1)*b ≤ m)
    (x : ZMod m) :
    (x - ((i*b : ℕ) : ZMod m)).val < b ↔ x.val / b = i := by
  rw [Nat.add_mul, one_mul] at hi
  have hv := ZMod.val_natCast_of_lt (show i*b < m by omega)
  rw [Nat.div_eq_iff hb]
  constructor
  · intro h
    have he := ZMod.val_add_of_lt (a := x - ((i*b : ℕ) : ZMod m))
      (b := ((i*b : ℕ) : ZMod m)) (by omega)
    rw [sub_add_cancel] at he
    omega
  · intro h
    rw [ZMod.val_sub (show ((i*b : ℕ) : ZMod m).val ≤ x.val by omega)]
    omega

theorem unique_owner (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d) (e : Site l × Axis) :
    ∃! i : Fin H, owns d (back d i e) := by
  have hb : 0 < 2*d := by omega
  have hm : H*(2*d) = (l timeAxis).val := by rw [hl]; ring
  have hm' : 2*d ≤ (l timeAxis).val := by
    exact (Nat.le_mul_of_pos_left _ (NeZero.pos H)).trans_eq hm
  let x := e.1 timeAxis + (d : ZMod (l timeAxis).val)
  have hi : x.val / (2*d) < H :=
    (Nat.div_lt_iff_lt_mul hb).mpr (hm.symm ▸ x.val_lt)
  have iff_owner (i : Fin H) : owns d (back d i e) ↔ x.val / (2*d) = i.val := by
    have hbound : (i.val+1)*(2*d) ≤ (l timeAxis).val :=
      (Nat.mul_le_mul_right (2*d) i.isLt).trans_eq hm
    simp only [owns, back, center, Pi.sub_apply, Pi.single_eq_same]
    rw [owns_shift hd hm', ← block_iff hb hbound, show 2*i.val*d = i.val*(2*d) by ring]
    unfold x
    rw [sub_add_eq_add_sub]
  exact ⟨⟨_,hi⟩, (iff_owner _).mpr rfl, fun j hj => Fin.ext ((iff_owner j).mp hj).symm⟩

end

section
/-!
Partition of the Wilson action into centered strips. Assign each spatial
boundary face to one strip first. The two half weights then give a
telescoping correction around the periodic time direction.
-/
variable {l : Size} {H : ℕ} [NeZero H]

private def endpoint (t : ℕ) (e : Site l × Axis) : ℝ :=
  if e.2 ≠ timeAxis ∧ (e.1 timeAxis).val = t then 1/2 else 0

private lemma split_weight (d : ℕ) (hd : 0 < d) (h : 2*d < (l timeAxis).val) (e : Site l × Axis) :
    weight d e + weight d (mirror e) =
      (if owns d e then 1 else 0) + endpoint d e - endpoint ((l timeAxis).val-d) e := by
  obtain ⟨x,a⟩ := e
  have hx := (x timeAxis).val_lt
  by_cases ha : a = timeAxis
  · subst a
    by_cases ht : owns d (x,timeAxis)
    all_goals
      simp only [ht, if_true, if_false]
      simp only [owns] at ht
      simp only [weight, active, mirror, if_true, Pi.sub_apply, Pi.single_eq_same,
        timeMirror, shifted_val, endpoint, ne_eq, not_true_eq_false, and_false,
        false_and, or_false, if_false, add_zero, sub_zero]
      split_ifs <;> first | omega | norm_num
  · by_cases hz : x timeAxis = 0
    · simp [weight, active, mirror, ha, timeMirror, hz, endpoint, owns, hd,
        hd.ne, show 0 ≠ (l timeAxis).val - d by omega]
      norm_num
    · have hp := mt (ZMod.val_eq_zero _).mp hz
      by_cases ht : owns d (x,a)
      all_goals
        simp only [ht, if_true, if_false]
        simp only [owns] at ht
        simp only [weight, active, mirror, ha, if_false, if_true, timeMirror,
          ZMod.neg_val, hz, endpoint, ne_eq, not_false_eq_true, and_true, true_and]
        split_ifs <;> first | omega | norm_num

private lemma shift_endpoint (d : ℕ) (hd : 0 < d) (h : 2*d < (l timeAxis).val) (x : ZMod (l timeAxis).val) :
    (x - ((2*d : ℕ) : ZMod (l timeAxis).val)).val = (l timeAxis).val - d ↔ x.val = d := by
  have hv := ZMod.val_natCast_of_lt (show d < (l timeAxis).val by omega)
  have hn : (d : ZMod (l timeAxis).val) ≠ 0 := by
    intro hz
    rw [hz, ZMod.val_zero] at hv
    omega
  have hm : (-(d : ZMod (l timeAxis).val)).val = (l timeAxis).val - d := by
    rw [ZMod.neg_val, if_neg hn, hv]
  rw [← hm, (ZMod.val_injective (l timeAxis).val).eq_iff, sub_eq_iff_eq_add]
  have e : -(d : ZMod (l timeAxis).val) + ((2*d : ℕ) : ZMod (l timeAxis).val) = (d : ZMod (l timeAxis).val) := by
    push_cast
    ring
  rw [e, ← (ZMod.val_injective (l timeAxis).val).eq_iff, hv]

private lemma endpoint_next (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d)
    (h : 2*d < (l timeAxis).val) (e : Site l × Axis) (i : Fin H) :
    endpoint ((l timeAxis).val-d) (back d (i+1) e) = endpoint d (back d i e) := by
  simp only [endpoint, back, center_next d hl, sub_add_eq_sub_sub, Pi.sub_apply,
    Pi.single_eq_same, shift_endpoint d hd h]
  rfl

theorem unity (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d) (hH : 2 ≤ H)
    (e : Site l × Axis) :
    (∑ i : Fin H, (weight d (back d i e) + weight d (mirror (back d i e)))) = 1 := by
  have h : 2*d < (l timeAxis).val := by
    have := Nat.mul_le_mul_right d (show 4 ≤ 2*H by omega)
    omega
  have he : (∑ i : Fin H, endpoint d (back d i e)) =
      ∑ i : Fin H, endpoint ((l timeAxis).val-d) (back d i e) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => (endpoint_next d hd hl h e i).symm
  simp only [split_weight d hd h, Finset.sum_sub_distrib, Finset.sum_add_distrib, he,
    add_sub_cancel_right]
  obtain ⟨i,hi,hu⟩ := unique_owner d hd hl e
  rw [Finset.sum_eq_single i]
  · rw [if_pos hi]
  · exact fun j _ hj => if_neg fun h' => hj (hu j h')
  · simp

end

section
/-! Translate both halves of every strip into the common lattice frame. -/

variable {g : GaugeGroup} {l : Size} {H : ℕ} [NeZero H]

def view (d : ℕ) (i : Fin H) (U : Configuration g l) : Configuration g l :=
  fun e => U (e.1 + center l d i, e.2)

omit [NeZero H] in
private theorem translated (d : ℕ) (i : Fin H) (U : Configuration g l) :
    energy d (view d i U) + energy d (timeMirrorLinks (view d i U)) =
      ∑ p : Site l × Directions, (weight d (back d i (p.1,p.2.val.2)) +
        weight d (mirror (back d i (p.1,p.2.val.2)))) * face U p := by
  rw [energy_reflect, energy, ← Finset.sum_add_distrib]
  refine Fintype.sum_equiv
    ((Equiv.addRight (center l d i)).prodCongr (Equiv.refl Directions)) _ _ ?_
  rintro ⟨x,a⟩
  have hf : face (view d i U) (x,a) = face U (x + center l d i,a) :=
    face_translate U x (center l d i) a
  simp [back, hf, add_mul]

theorem tiled (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d) (hH : 2 ≤ H)
    (U : Configuration g l) :
    (∑ i : Fin H, (energy d (view d i U) + energy d (timeMirrorLinks (view d i U)))) =
      wilsonEnergy U := by
  simp_rw [translated]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul, unity d hd hl hH, one_mul]
  rfl

end

section
/-! Reconstruct each Wilson link from precisely one independent sample.
On a shared spatial face the right boundary of strip i is the left
boundary of strip i+1. Incoming temporal links reverse orientation. -/
variable {g : GaugeGroup} {l : Size} {H : ℕ} [NeZero H]

abbrev Edge (l : Size) := Site l × Axis
abbrev Samples (g : GaugeGroup) (l : Size) (H : ℕ) := Arrays (Fin H) (Configuration g l)

def front (d : ℕ) (i : Fin H) (e : Edge l) : Edge l := (e.1 + center l d i,e.2)

def source (d : ℕ) (i : Fin H) (e : Edge l) : Fin 4 × Fin H × Edge l :=
  if pos e then (3,i,e)
  else if pos (mirror e) then
    if atSlice d (mirror e) then (0,i,mirror e) else (2,i,mirror e)
  else (1,i,e)

def selectEdge (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d) (e : Edge l) :
    Fin 4 × Fin H × Edge l :=
  let i := (unique_owner d hd hl e).exists.choose
  source d i (back d i e)

lemma select_front (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d) (i : Fin H)
    {e : Edge l} (ho : owns d e) :
    selectEdge d hd hl (front d i e) = source d i e := by
  have hb : back d i (front d i e) = e := by simp [front,back]
  have hi := (unique_owner d hd hl (front d i e)).unique
    (unique_owner d hd hl (front d i e)).exists.choose_spec (hb.symm ▸ ho : owns d (back d i (front d i e)))
  unfold selectEdge
  dsimp only
  rw [hi,hb]

lemma select_inj (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d) :
    Function.Injective (selectEdge d hd hl) := by
  let undo (s : Fin 4 × Fin H × Edge l) :=
    front d s.2.1 (if s.1 = 0 ∨ s.1 = 2 then mirror s.2.2 else s.2.2)
  have hs (i : Fin H) (e : Edge l) : undo (source d i e) = front d i e := by
    unfold source
    split_ifs <;> simp [undo,show mirror (mirror e) = e from mirror_involutive l e]
  suffices Function.LeftInverse undo (selectEdge d hd hl) from this.injective
  intro e
  simp [selectEdge,hs,back,front]

def orient (k : Fin 4) (e : Edge l) (x : g.image) : g.image :=
  if k = 2 ∧ e.2 = timeAxis then x⁻¹ else x

def assemble (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d)
    (z : Samples g l H) : Configuration g l :=
  fun e => let s := selectEdge d hd hl e
           orient s.1 e (Thermal.get z s.1 s.2.1 s.2.2)

theorem assemble_mp (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d) :
    MeasurePreserving (assemble (g:=g) d hd hl) (arraysLaw (Fin H) (prior g l μ)) (prior g l μ) := by
  apply paste_mp μ (selectEdge d hd hl) (select_inj d hd hl)
    (fun e => orient (selectEdge d hd hl e).1 e)
  intro e
  unfold orient
  split
  · have h : MeasurePreserving Inv.inv μ μ := by
      have hp : MeasurePreserving (Inv.inv ∘ Prod.fst) (μ.prod μ) μ :=
        measurePreserving_snd.comp (measurePreserving_mul_prod_inv μ μ)
      have hm := hp.map_eq
      rw [← Measure.map_map measurable_inv measurable_fst,
        (measurePreserving_fst (μ := μ) (ν := μ)).map_eq] at hm
      exact ⟨measurable_inv,hm⟩
    exact h
  exact MeasurePreserving.id μ

end

section
/-! Read a link in the coordinate system centered on one strip. -/
variable {g : GaugeGroup} {l : Size} {H : ℕ} [NeZero H]

lemma mirror_time :
    timeMirrorLinks (g:=g) (l:=l) = fun U e =>
      if e.2 = timeAxis then (U (mirror e))⁻¹ else U (mirror e) := by
  funext U f
  by_cases h : f.2 = timeAxis <;> simp [timeMirrorLinks,mirror,h]

theorem read (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d)
    (z : Samples g l H) (i : Fin H) (e : Edge l) (ho : owns d e) :
    assemble d hd hl z (front d i e) =
      if pos e then z.2.2.2 i e
      else if pos (mirror e) then
        if atSlice d (mirror e) then z.1 i (mirror e) else timeMirrorLinks (z.2.2.1 i) e
      else z.2.1 i e := by
  unfold assemble
  dsimp only
  rw [select_front d hd hl i ho]
  by_cases hp : pos e
  · simp [source,hp,orient,Thermal.get]
  by_cases hn : pos (mirror e)
  · by_cases ha : atSlice d (mirror e)
    · simp [source,hp,hn,ha,orient,Thermal.get]
    simp only [source, hp, hn, ha, if_false, if_true, orient, front]
    rw [mirror_time]
    simp [Thermal.get]
  simp [source,hp,hn,orient,Thermal.get]

lemma mirror_eq_of {U V : Configuration g l} {e : Site l × Axis}
    (h : U (mirror e) = V (mirror e)) : timeMirrorLinks U e = timeMirrorLinks V e := by
  by_cases ht : e.2 = timeAxis <;> simp only [timeMirrorLinks, mirror, ht, if_true,
    if_false] at h ⊢
  · exact congrArg Inv.inv h
  exact h

end

section
/-! The shared cut is the right boundary for one weight and the left
boundary for the next. Only temporal bonds are inverted. -/
variable {g : GaugeGroup} {l : Size} {H : ℕ} [NeZero H]

lemma shift_end {d : ℕ} (hl : (l timeAxis).val = 2*H*d) (i : Fin H)
    {e : Edge l} (he : atSlice d e) : front d i e = front d (i+1) (mirror e) := by
  obtain ⟨x,a⟩ := e
  obtain ⟨ht,ha⟩ : (x timeAxis).val = d ∧ a ≠ timeAxis := he
  have hx : x timeAxis = (d : ZMod (l timeAxis).val) := by rw [← ht, ZMod.natCast_zmod_val]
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
    by_cases hj : j = timeAxis
    · subst j
      simp [timeMirror,hx]
    · simp [timeMirror,hj]
  simp [mirror,ha,he]

variable (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d) (hH : 2 ≤ H) (z : Samples g l H)

omit [NeZero H] in
include hH in
lemma positive_of_active {e : Edge l} (he : active d e) (hz : ¬atSlice 0 e)
    (hl : (l timeAxis).val = 2*H*d) (hd : 0 < d) : pos e := by
  have hl' : 4*d ≤ (l timeAxis).val := by rw [hl]; exact Nat.mul_le_mul_right _ (by omega)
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
  have ev : Even (l timeAxis).val := by rw [hl]; exact (even_two.mul_right _).mul_right _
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

end

end Rect
