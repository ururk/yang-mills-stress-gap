import ThermalOwner
import ThermalWeight
import ThermalPaste
import ThermalMark

/-! Reconstruct each Wilson link from precisely one independent sample.
On a shared spatial face the right boundary of strip i is the left
boundary of strip i+1. Incoming temporal links reverse orientation. -/
noncomputable section
namespace WilsonStrip
open WilsonCut YangMills YangMills.Wilson Thermal MeasureTheory
open scoped Classical

variable {g : GaugeGroup} {l : ℕ+} {H : ℕ} [NeZero H]

abbrev Edge (l : ℕ+) := Site l × Axis
abbrev Samples (g : GaugeGroup) (l : ℕ+) (H : ℕ) := Arrays (Fin H) (Configuration g l)

def front (d : ℕ) (i : Fin H) (e : Edge l) : Edge l := (e.1 + center l d i,e.2)

def source (d : ℕ) (i : Fin H) (e : Edge l) : Fin 4 × Fin H × Edge l :=
  if pos e then (3,i,e)
  else if pos (mirror e) then
    if atSlice d (mirror e) then (0,i,mirror e) else (2,i,mirror e)
  else (1,i,e)

def selectEdge (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d) (e : Edge l) :
    Fin 4 × Fin H × Edge l :=
  let i := (unique_owner d hd hl e).exists.choose
  source d i (back d i e)

lemma select_front (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d) (i : Fin H)
    {e : Edge l} (ho : owns d e) :
    selectEdge d hd hl (front d i e) = source d i e := by
  have hb : back d i (front d i e) = e := by simp [front,back]
  have hi := (unique_owner d hd hl (front d i e)).unique
    (unique_owner d hd hl (front d i e)).exists.choose_spec (hb.symm ▸ ho : owns d (back d i (front d i e)))
  unfold selectEdge
  dsimp only
  rw [hi,hb]

lemma select_inj (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d) :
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

def assemble (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d)
    (z : Samples g l H) : Configuration g l :=
  fun e => let s := selectEdge d hd hl e
           orient s.1 e (Thermal.get z s.1 s.2.1 s.2.2)

theorem assemble_mp (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d) :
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

end WilsonStrip
