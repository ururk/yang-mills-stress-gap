import RectAction
import RectMatch

/-! Extending the ambient time circle beyond the end of a half-strip
does not alter any unmarked cyclic integral of that strip. -/
noncomputable section
namespace Rect
open YangMills (Axis GaugeGroup Directions timeAxis)
open Thermal MeasureTheory
open scoped WilsonCut
open scoped Classical
variable {l m : Size} {g : GaugeGroup}

def Parallel (l m : Size) := ∀ a : Axis, a ≠ timeAxis → l a = m a

private def injectSite (m : Size) (x : Site l) : Site m := fun a => ((x a).val : ZMod (m a).val)

private lemma val_inject (hle : l ≤ m) (x : Site l) (a : Axis) :
    (injectSite m x a).val = (x a).val :=
  ZMod.val_natCast_of_lt ((x a).val_lt.trans_le (hle a))

private lemma site_inj (hle : l ≤ m) : Function.Injective (injectSite (l:=l) m) := by
  intro x y h
  funext a
  exact (ZMod.val_injective _)
    (by rw [← val_inject hle x a, ← val_inject hle y a, h])

private lemma hit (hs : Parallel l m) (x : Site m) (hx : (x timeAxis).val < (l timeAxis).val) :
    injectSite m (injectSite l x) = x := by
  funext a
  have hv : (x a).val < (l a).val := by
    by_cases ha : a = timeAxis
    · exact ha.symm ▸ hx
    rw [hs a ha]
    exact (x a).val_lt
  simp only [injectSite,ZMod.val_natCast_of_lt hv,ZMod.natCast_zmod_val]

private lemma cast_succ {u v : ℕ+} (x : ZMod u.val)
    (he : u = v ∨ x.val + 1 < u.val) :
    ((x+1).val : ZMod v.val) = (x.val : ZMod v.val) + 1 := by
  rcases he with rfl|hx
  · simp
  have h1 : (1 : ZMod u.val).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_add_of_lt (by omega : x.val + (1 : ZMod u.val).val < u.val), h1]
  simp

private lemma move (hs : Parallel l m) (x : Site l) (a : Axis)
    (ha : a = timeAxis → (x a).val + 1 < (l a).val) :
    injectSite m (x + Pi.single a 1) = injectSite m x + Pi.single a 1 := by
  funext b
  by_cases hb : b = a
  · subst b
    simp only [injectSite,Pi.add_apply,Pi.single_eq_same]
    refine cast_succ _ ?_
    by_cases ht : a = timeAxis
    · exact .inr (ha ht)
    exact .inl (hs a ht)
  simp [injectSite,hb]

private def pull (l : Size) (U : Configuration g m) : Configuration g l :=
  fun e => U (injectSite m e.1, e.2)

private lemma energy_pull (hle : l ≤ m) (hs : Parallel l m) {d : ℕ}
    (hd : d < (l timeAxis).val) (U : Configuration g m) :
    energy d (pull l U) = energy d U := by
  let e : Site l × Directions → Site m × Directions := Prod.map (injectSite m) id
  have hi : Function.Injective e := (site_inj hle).prodMap Function.injective_id
  refine Fintype.sum_of_injective e hi _ _ ?_ ?_
  · rintro ⟨x,ab⟩ hx
    have hn : ¬ active d (x,ab.val.2) := by
      intro hy
      have h : (x timeAxis).val ≤ d := hy.elim le_of_lt (fun h => h.1.le)
      exact hx ⟨(injectSite l x,ab), Prod.ext (hit hs x (h.trans_lt hd)) rfl⟩
    simp [weight,hn]
  rintro ⟨x,ab⟩
  have hw : weight d (injectSite m x,ab.val.2) = weight d (x,ab.val.2) := by
    simp only [weight,active,val_inject hle]
    congr 1
  simp only [e, Prod.map_apply, id_eq, hw]
  by_cases ha : active d (x,ab.val.2)
  · have h1 : ab.val.1 ≠ timeAxis := (ab.property.trans_le (Fin.le_last _)).ne
    have h2 : ab.val.2 = timeAxis → (x ab.val.2).val + 1 < (l ab.val.2).val := by
      intro h
      have hv : (x timeAxis).val < d := ha.resolve_right (fun hh => hh.2 h)
      rw [h]
      omega
    simp only [face,plaquette,pull,move hs x ab.val.1 (fun h => (h1 h).elim),
      move hs x ab.val.2 h2]
  simp [weight,ha]

private lemma boltz_pull (hle : l ≤ m) (hs : Parallel l m) {d : ℕ}
    (hd : d < (l timeAxis).val) (β : ℝ) (t x a : Configuration g m) :
    boltz g m d β (t,x,a) = boltz g l d β (pull l t,pull l x,pull l a) := by
  have hp : part d (pull l t) (pull l x) (pull l a) = pull l (part d t x a) := by
    funext e
    simp only [part,pull,atSlice,val_inject hle]
    congr 1
    congr 1
  simp only [boltz,ContinuousMap.coe_mk,hp,energy_pull hle hs hd]

theorem partition_extend (μ : Measure g.image) [IsProbabilityMeasure μ] (hle : l ≤ m)
    (hs : Parallel l m) {d : ℕ} (hd : d < (l timeAxis).val) (β : ℝ) (H : ℕ) (hH : 0 < H) :
    partition (prior g m μ) (strip (prior g m μ) (boltz g m d β) 1) H =
    partition (prior g l μ) (strip (prior g l μ) (boltz g l d β) 1) H := by
  have hp : MeasurePreserving (pull (g:=g) (m:=m) l) (prior g m μ) (prior g l μ) :=
    pick_mp μ _ ((site_inj hle).prodMap Function.injective_id)
  exact partition_map hp _ _ (boltz_pull hle hs hd β) H hH

end Rect
