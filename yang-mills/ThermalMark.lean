import CutLocal
import Reflection
import CutPositive

/-! A mark at the center of a strip. The two independent half-configurations
are read in opposite time orientations. The spatial links at time zero
are shared, as are the unused links at the far reflection plane. -/
noncomputable section
namespace WilsonStrip
open YangMills YangMills.Wilson WilsonCut Filter
open scoped Classical

variable {g : GaugeGroup} {l : ℕ+} {C : WilsonFamily g}

def stitch (t a b : Configuration g l) : Configuration g l :=
  fun e => if pos e then b e else if pos (mirror e) then timeMirrorLinks a e else t e

theorem stitch_cont (g : GaugeGroup) (l : ℕ+) :
    Continuous (fun z : Configuration g l × Configuration g l × Configuration g l =>
      stitch z.1 z.2.1 z.2.2) := by
  apply continuous_pi
  intro e
  by_cases h : pos e
  · simp only [stitch, if_pos h]
    fun_prop
  by_cases k : pos (mirror e)
  · simp only [stitch, if_neg h, if_pos k, timeMirrorLinks]
    split <;> fun_prop
  simp only [stitch, if_neg h, if_neg k]
  fun_prop

lemma mirror_eq_of {U V : Configuration g l} {e : Site l × Axis}
    (h : U (mirror e) = V (mirror e)) : timeMirrorLinks U e = timeMirrorLinks V e := by
  by_cases ht : e.2 = timeAxis <;> simp only [timeMirrorLinks, mirror, ht, if_true,
    if_false] at h ⊢
  · exact congrArg Inv.inv h
  exact h

theorem stitch_mirror (hl : Even l.val) (t a b : Configuration g l) :
    timeMirrorLinks (stitch t a b) = stitch t b a := by
  funext e
  have hinv := mirror_involutive l e
  by_cases hp : pos e
  · have hd := disjoint hl e hp
    have he : stitch t a b (mirror e) = timeMirrorLinks a (mirror e) := by
      simp [stitch,hd,hinv,hp]
    rw [mirror_eq_of he,mirrorLinks_involutive g l]
    simp [stitch,hp]
  by_cases hn : pos (mirror e)
  · have he : stitch t a b (mirror e) = b (mirror e) := by simp [stitch,hn]
    rw [mirror_eq_of he]
    simp [stitch,hp,hn]
  rw [fixed hl _ e hp hn]
  simp [stitch,hp,hn]

def mark (C : WilsonFamily g) (hr : WilsonRegularity C) (v : C.Token) (N p : ℕ) :
    C(Configuration g (C.period p * C.denominator N) ×
      Configuration g (C.period p * C.denominator N) ×
      Configuration g (C.period p * C.denominator N), ℂ) :=
  ⟨fun z => C.insertion N p v 0 (stitch z.1 z.2.1 z.2.2), by
    exact hr.continuous N p v 0 |>.comp
      (stitch_cont _ _)⟩

theorem mark_symm (hr : WilsonRegularity C) {v : C.Token} (hv : WilsonPair.Reflected C v) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ p : ℕ, Even (C.period p).val →
      ∀ t a b, star (mark C hr v N p (t,b,a)) = mark C hr v N p (t,a,b) := by
  filter_upwards [hv] with N hN
  intro p hp t a b
  have hl : Even (C.period p * C.denominator N).val := hp.mul_right _
  have he : timeMirror (0 : Site (C.period p * C.denominator N)) = 0 := by
    funext j
    change (if j = timeAxis then -(0 : ZMod _) else 0) = 0
    split
    · exact neg_zero
    · rfl
  have h := hN p 0 (stitch t a b)
  rw [he, stitch_mirror hl] at h
  exact h.symm

end WilsonStrip
