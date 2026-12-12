import Mathlib
import YangMills.Existence

/-! The site reflection across two opposite time slices on a periodic
lattice. A temporal edge at time t is mirrored to time −t−1. -/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson

variable {l : ℕ+} {g : GaugeGroup}

def mirror (e : Site l × Axis) : Site l × Axis :=
  (if e.2 = timeAxis then timeMirror e.1 - Pi.single e.2 1 else timeMirror e.1, e.2)

def pos (e : Site l × Axis) : Prop :=
  (0 < (e.1 timeAxis).val ∨ e.2 = timeAxis) ∧ (e.1 timeAxis).val < l.val / 2

lemma time_involutive (x : Site l) : timeMirror (timeMirror x) = x := by
  ext a
  by_cases h : a = timeAxis <;> simp [timeMirror, h]

lemma time_shift (x : Site l) :
    timeMirror (timeMirror x - Pi.single timeAxis 1) - Pi.single timeAxis 1 = x := by
  ext a
  by_cases h : a = timeAxis
  · simp [h, timeMirror]
  · simp [timeMirror, h]

theorem mirror_involutive (l : ℕ+) : Function.Involutive (mirror (l := l)) := by
  rintro ⟨x, a⟩
  by_cases h : a = timeAxis
  · simp [mirror, h, time_shift]
  · simp [mirror, h, time_involutive]

theorem mirrorLinks_involutive (g : GaugeGroup) (l : ℕ+) :
    Function.Involutive (timeMirrorLinks (g := g) (l := l)) := by
  intro U
  funext e
  obtain ⟨x, a⟩ := e
  by_cases h : a = timeAxis
  · simp [timeMirrorLinks, h, time_shift]
  · simp [timeMirrorLinks, h, time_involutive]

lemma shifted_val {m : ℕ} [NeZero m] (t : ZMod m) :
    (-t - 1).val = m - 1 - t.val := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    have ht := t.val_lt
    rw [show -t - 1 = -1 - t by abel, ZMod.val_sub, ZMod.val_neg_one]
    · simp
    · rw [ZMod.val_neg_one]
      omega

lemma neg_time_iff (hl : Even l.val) (x : Site l) :
    pos (mirror (x, timeAxis)) ↔ l.val / 2 ≤ (x timeAxis).val := by
  simp only [pos, mirror, if_true, Pi.sub_apply, Pi.single_eq_same, timeMirror,
    or_true, true_and, shifted_val]
  obtain ⟨m, hm⟩ := hl
  have ht := (x timeAxis).val_lt
  have hp := l.property
  omega

lemma neg_space_iff (hl : Even l.val) (x : Site l) {a : Axis} (ha : a ≠ timeAxis) :
    pos (mirror (x, a)) ↔ l.val / 2 < (x timeAxis).val := by
  obtain ⟨m, hm⟩ := hl
  have ht := (x timeAxis).val_lt
  by_cases hx : x timeAxis = 0
  · simp [pos, mirror, ha, timeMirror, hx]
  · simp [pos, mirror, ha, timeMirror, ZMod.neg_val, hx]
    omega

lemma boundary (hl : Even l.val) (x : Site l)
    (ht : (x timeAxis).val = 0 ∨ (x timeAxis).val = l.val / 2) : timeMirror x = x := by
  funext a
  by_cases ha : a = timeAxis
  · subst a
    simp only [timeMirror, if_true]
    by_cases h : x timeAxis = 0
    · simp [h]
    apply ZMod.val_injective
    rw [ZMod.neg_val, if_neg h]
    have hn := mt (ZMod.val_eq_zero _).mp h
    obtain ⟨m, hm⟩ := hl
    omega
  · simp [timeMirror, ha]

theorem fixed (hl : Even l.val) (U : Configuration g l) (e : Site l × Axis)
    (h : ¬ pos e) (h' : ¬ pos (mirror e)) : timeMirrorLinks U e = U e := by
  obtain ⟨x, a⟩ := e
  by_cases ha : a = timeAxis
  · subst a
    rw [neg_time_iff hl] at h'
    exact (h ⟨.inr rfl, lt_of_not_ge h'⟩).elim
  · rw [neg_space_iff hl x ha] at h'
    simp only [pos, ha, or_false] at h
    have ht : (x timeAxis).val = 0 ∨ (x timeAxis).val = l.val / 2 := by omega
    simp [timeMirrorLinks, ha, boundary hl x ht]

theorem disjoint (hl : Even l.val) (e : Site l × Axis) (h : pos e) :
    ¬ pos (mirror e) := by
  obtain ⟨x, a⟩ := e
  by_cases ha : a = timeAxis
  · subst a
    rw [neg_time_iff hl]
    exact not_le_of_gt h.2
  · rw [neg_space_iff hl x ha]
    exact not_lt_of_ge h.2.le

end WilsonCut
