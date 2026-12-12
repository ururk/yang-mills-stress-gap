import ThermalChoose

/-! Read a link in the coordinate system centered on one strip. -/
noncomputable section
namespace WilsonStrip
open YangMills YangMills.Wilson WilsonCut Thermal
open scoped Classical

variable {g : GaugeGroup} {l : ℕ+} {H : ℕ} [NeZero H]

lemma mirror_time :
    timeMirrorLinks (g:=g) (l:=l) = fun U e =>
      if e.2 = timeAxis then (U (mirror e))⁻¹ else U (mirror e) := by
  funext U f
  by_cases h : f.2 = timeAxis <;> simp [timeMirrorLinks,mirror,h]

theorem read (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d)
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

theorem mirror_slice {d : ℕ} (hd : 0 < d) {e : Edge l} (he : atSlice d e) :
    ((mirror e).1 timeAxis).val = l.val - d := by
  obtain ⟨x,a⟩ := e
  obtain ⟨ht,ha⟩ : (x timeAxis).val = d ∧ a ≠ timeAxis := he
  have hx : x timeAxis ≠ 0 := by intro hx; rw [hx, ZMod.val_zero] at ht; omega
  simp only [mirror,ha,if_false,timeMirror,if_true,ZMod.neg_val,if_neg hx,ht]

theorem inside {d : ℕ} (hd : 0 < d) (hl : l.val = 2*H*d) (hH : 2 ≤ H)
    (z : Samples g l H) (i : Fin H) (e : Edge l)
    (ho : (e.1 timeAxis).val < d ∨ l.val - d < (e.1 timeAxis).val) :
    assemble d hd hl z (front d i e) = stitch (z.2.1 i) (z.2.2.1 i) (z.2.2.2 i) e := by
  have hl' : 4*d ≤ l.val := by rw [hl]; exact Nat.mul_le_mul_right _ (by omega)
  have ha : ¬ atSlice d (mirror e) := by
    intro he
    have ht := mirror_slice hd he
    rw [mirror_involutive l] at ht
    omega
  rw [read d hd hl z i e (by unfold owns; omega)]
  simp [stitch,ha]

end WilsonStrip
