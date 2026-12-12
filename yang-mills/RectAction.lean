import RectBase
import ThermalStrip

noncomputable section
namespace Rect
open YangMills (Axis GaugeGroup Directions timeAxis)
open Thermal MeasureTheory
open scoped Classical WilsonCut Matrix.Norms.Frobenius

section
/-! The site reflection across two opposite time slices on a periodic
lattice. A temporal edge at time t is mirrored to time −t−1. -/
variable {l : Size} {g : GaugeGroup}

def mirror (e : Site l × Axis) : Site l × Axis :=
  (if e.2 = timeAxis then timeMirror e.1 - Pi.single e.2 1 else timeMirror e.1, e.2)

def pos (e : Site l × Axis) : Prop :=
  (0 < (e.1 timeAxis).val ∨ e.2 = timeAxis) ∧ (e.1 timeAxis).val < (l timeAxis).val / 2

lemma time_involutive (x : Site l) : timeMirror (timeMirror x) = x := by
  ext a
  by_cases h : a = timeAxis <;> simp [timeMirror, h]

lemma time_shift (x : Site l) :
    timeMirror (timeMirror x - Pi.single timeAxis 1) - Pi.single timeAxis 1 = x := by
  ext a
  by_cases h : a = timeAxis
  · simp [h, timeMirror]
  · simp [timeMirror, h]

theorem mirror_involutive (l : Size) : Function.Involutive (mirror (l := l)) := by
  rintro ⟨x, a⟩
  by_cases h : a = timeAxis
  · subst a
    simp [mirror]
    exact time_shift x
  · simp [mirror, h, time_involutive]

theorem mirrorLinks_involutive (g : GaugeGroup) (l : Size) :
    Function.Involutive (timeMirrorLinks (g := g) (l := l)) := by
  intro U
  funext e
  obtain ⟨x, a⟩ := e
  by_cases h : a = timeAxis
  · subst a
    simp [timeMirrorLinks, time_shift]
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

lemma neg_time_iff (hl : Even (l timeAxis).val) (x : Site l) :
    pos (mirror (x, timeAxis)) ↔ (l timeAxis).val / 2 ≤ (x timeAxis).val := by
  simp only [pos, mirror, if_true, Pi.sub_apply, Pi.single_eq_same, timeMirror,
    or_true, true_and, shifted_val]
  obtain ⟨m, hm⟩ := hl
  have ht := (x timeAxis).val_lt
  have hp := (l timeAxis).property
  omega

lemma neg_space_iff (hl : Even (l timeAxis).val) (x : Site l) {a : Axis} (ha : a ≠ timeAxis) :
    pos (mirror (x, a)) ↔ (l timeAxis).val / 2 < (x timeAxis).val := by
  obtain ⟨m, hm⟩ := hl
  have ht := (x timeAxis).val_lt
  by_cases hx : x timeAxis = 0
  · simp [pos, mirror, ha, timeMirror, hx]
  · simp [pos, mirror, ha, timeMirror, ZMod.neg_val, hx]
    omega

lemma boundary (hl : Even (l timeAxis).val) (x : Site l)
    (ht : (x timeAxis).val = 0 ∨ (x timeAxis).val = (l timeAxis).val / 2) : timeMirror x = x := by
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

theorem fixed (hl : Even (l timeAxis).val) (U : Configuration g l) (e : Site l × Axis)
    (h : ¬ pos e) (h' : ¬ pos (mirror e)) : timeMirrorLinks U e = U e := by
  obtain ⟨x, a⟩ := e
  by_cases ha : a = timeAxis
  · subst a
    rw [neg_time_iff hl] at h'
    exact (h ⟨.inr rfl, lt_of_not_ge h'⟩).elim
  · rw [neg_space_iff hl x ha] at h'
    simp only [pos, ha, or_false] at h
    have ht : (x timeAxis).val = 0 ∨ (x timeAxis).val = (l timeAxis).val / 2 := by omega
    simp [timeMirrorLinks, ha, boundary hl x ht]

theorem disjoint (hl : Even (l timeAxis).val) (e : Site l × Axis) (h : pos e) :
    ¬ pos (mirror e) := by
  obtain ⟨x, a⟩ := e
  by_cases ha : a = timeAxis
  · subst a
    rw [neg_time_iff hl]
    exact not_le_of_gt h.2
  · rw [neg_space_iff hl x ha]
    exact not_lt_of_ge h.2.le

end

section
/-!
Wilson action on the strip from time zero through time d. A temporal face
uses the time of its lower endpoint. Spatial faces on the two bounding
slices have weight one half, allowing neighboring strips to share them.
-/
variable {g : GaugeGroup} {l : Size}

def active (d : ℕ) (e : Site l × Axis) : Prop :=
  (e.1 timeAxis).val < d ∨ ((e.1 timeAxis).val = d ∧ e.2 ≠ timeAxis)

def weight (d : ℕ) (e : Site l × Axis) : ℝ :=
  if active d e then
    if e.2 ≠ timeAxis ∧ ((e.1 timeAxis).val = 0 ∨ (e.1 timeAxis).val = d) then 1/2 else 1
  else 0

def face (U : Configuration g l) (p : Site l × Directions) : ℝ :=
  1 - (plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace.re / ((g.n+1 : ℕ) : ℝ)

def energy (d : ℕ) (U : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions, weight d (p.1,p.2.val.2) * face U p

theorem face_translate (U : Configuration g l) (x b : Site l) (a : Directions) :
    face (fun e => U (e.1+b,e.2)) (x,a) = face U (x+b,a) := by
  simp [face, plaquette, add_right_comm x (Pi.single _ _) b]

theorem energy_continuous (g : GaugeGroup) (l : Size) (d : ℕ) :
    Continuous (energy (g := g) (l := l) d) := by
  apply continuous_finsetSum
  intro p _
  have hp : Continuous (fun U : Configuration g l => plaquette U p.1 p.2.val.1 p.2.val.2) := by
    unfold plaquette
    fun_prop
  have ht := hp.subtype_val.subtype_val.matrix_trace
  exact continuous_const.mul (continuous_const.sub ((Complex.continuous_re.comp ht).div_const _))

-- Adapted from CutAction. The plaquette trace identity is independent of the width.
private lemma space_shift (x : Site l) {a : Axis} (ha : a ≠ timeAxis) :
    timeMirror (x + Pi.single a 1) = timeMirror x + Pi.single a 1 := by
  funext b
  by_cases hb : b = timeAxis
  · simp [timeMirror, hb, Ne.symm ha]
  · simp [timeMirror, hb]

private lemma lower_axis {a b : Axis} (h : a < b) : a ≠ timeAxis :=
  (h.trans_le (Fin.le_last b)).ne

private def reTr (u : g.image) : ℝ := u.val.val.trace.re

private lemma trace_comm (u v : g.image) : reTr (u * v) = reTr (v * u) := by
  change (u.val.val * v.val.val).trace.re = (v.val.val * u.val.val).trace.re
  rw [Matrix.trace_mul_comm]

private lemma trace_inv (u : g.image) : reTr u⁻¹ = reTr u := by
  change (star u.val.val).trace.re = u.val.val.trace.re
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp

private lemma reverse_face (a b c d : g.image) :
    reTr (c * (b⁻¹ * (a⁻¹ * d))) = reTr (a * (b * (c⁻¹ * d⁻¹))) := by
  rw [← trace_inv (a * (b * (c⁻¹ * d⁻¹))),
    show (a * (b * (c⁻¹ * d⁻¹)))⁻¹ = d * (c * (b⁻¹ * a⁻¹)) by group,
    trace_comm d]
  simp only [mul_assoc]

private lemma trace_reflect (U : Configuration g l) (x : Site l) {a b : Axis}
    (hab : a < b) :
    reTr (plaquette (timeMirrorLinks U) x a b) =
      reTr (plaquette U (mirror (x,b)).1 a b) := by
  have ha := lower_axis hab
  by_cases hb : b = timeAxis
  · subst b
    let y := timeMirror x - Pi.single timeAxis 1
    have h1 : timeMirror x = y + Pi.single timeAxis 1 := (sub_add_cancel _ _).symm
    have h2 : timeMirror (x + Pi.single a 1) - Pi.single timeAxis 1 = y + Pi.single a 1 := by
      rw [space_shift x ha]
      unfold y
      abel
    have h3 : timeMirror (x + Pi.single timeAxis 1) = y := by
      funext i
      by_cases hi : i = timeAxis
      · simp [timeMirror, y, hi, sub_eq_add_neg, add_comm]
      · simp [timeMirror, y, hi]
    simp only [plaquette, timeMirrorLinks, mirror, ha, if_false, if_true, h2, h3, inv_inv]
    change reTr (U (timeMirror x,a) * ((U (y + Pi.single a 1,timeAxis))⁻¹ *
      ((U (y,a))⁻¹ * U (y,timeAxis)))) = reTr (plaquette U y a timeAxis)
    rw [h1]
    exact reverse_face _ _ _ _
  · simp [plaquette, timeMirrorLinks, mirror, ha, hb, space_shift x ha, space_shift x hb]

private abbrev Face (l : Size) := Site l × Directions

private def edge (p : Face l) : Site l × Axis := (p.1, p.2.val.2)

private def reflect (p : Face l) : Face l := ((mirror (edge p)).1, p.2)

private lemma edge_reflect (p : Face l) : edge (reflect p) = mirror (edge p) := rfl

private lemma reflect_twice (l : Size) : Function.Involutive (reflect (l := l)) := by
  intro p
  have he := congrArg Prod.fst (mirror_involutive l (edge p))
  exact Prod.ext he rfl

private lemma active_space (d : ℕ) (x : Site l) {a : Axis} (ha : a ≠ timeAxis)
    (hx : (x timeAxis).val ≤ d) : active d (x,a) :=
  hx.lt_or_eq.imp id (fun h => ⟨h,ha⟩)

private lemma face_equal (d : ℕ) (hd : d < (l timeAxis).val) (U V : Configuration g l)
    (he : ∀ e, active d e → U e = V e) (x : Site l) {a b : Axis}
    (hab : a < b) (hx : active d (x,b)) : plaquette U x a b = plaquette V x a b := by
  have ha := lower_axis hab
  have ht : (x timeAxis).val ≤ d := hx.elim le_of_lt (fun h => h.1.le)
  have h₁ := he (x,a) (active_space _ _ ha ht)
  have h₂ := he (x + Pi.single a 1,b) (by simpa [active, Ne.symm ha] using hx)
  have hu : ((x + Pi.single b 1 : Site l) timeAxis).val ≤ d := by
    by_cases hb : b = timeAxis
    · subst b
      have hk : (x timeAxis).val < d := by simpa [active] using hx
      have h1 : (1 : ZMod (l timeAxis).val).val ≤ 1 := by
        rw [ZMod.val_one_eq_one_mod]
        exact Nat.mod_le _ _
      have hsum : (x timeAxis).val + (1 : ZMod (l timeAxis).val).val ≤ d := by omega
      rw [Pi.add_apply, Pi.single_eq_same, ZMod.val_add_of_lt (hsum.trans_lt hd)]
      exact hsum
    · simpa [Ne.symm hb] using ht
  have h₃ := he (x + Pi.single b 1,a) (active_space _ _ ha hu)
  rw [plaquette, plaquette, h₁, h₂, h₃, he _ hx]

theorem energy_eq (d : ℕ) (hd : d < (l timeAxis).val) (U V : Configuration g l)
    (he : ∀ e, active d e → U e = V e) : energy d U = energy d V := by
  apply Finset.sum_congr rfl
  intro p _
  by_cases hx : active d (p.1,p.2.val.2)
  · unfold face
    rw [face_equal d hd U V he p.1 p.2.property hx]
  · simp [weight, hx]

theorem energy_reflect (d : ℕ) (U : Configuration g l) :
    energy d (timeMirrorLinks U) =
      ∑ p : Site l × Directions, weight d (mirror (p.1,p.2.val.2)) * face U p := by
  refine Fintype.sum_bijective reflect (reflect_twice l).bijective _ _ (fun p => ?_)
  change weight d (edge p) * (1 - reTr (plaquette (timeMirrorLinks U) p.1 p.2.val.1 p.2.val.2)
      / ((g.n+1 : ℕ) : ℝ)) = weight d (mirror (edge (reflect p))) * face U (reflect p)
  rw [edge_reflect, mirror_involutive l (edge p), trace_reflect U p.1 p.2.property]
  rfl

end

section
/-! Half of a two-unit Wilson strip. Spatial links at 0 and d are read
from their respective boundary configurations. All other active links
come from one independent sample of the product Haar law. -/
variable {g : GaugeGroup} {l : Size}

def atSlice (d : ℕ) (e : Site l × Axis) : Prop :=
  (e.1 timeAxis).val = d ∧ e.2 ≠ timeAxis

def part (d : ℕ) (t x a : Configuration g l) : Configuration g l :=
  fun e => if atSlice 0 e then t e else if atSlice d e then x e else a e

theorem part_cont (g : GaugeGroup) (l : Size) (d : ℕ) :
    Continuous (fun z : Configuration g l × Configuration g l × Configuration g l =>
      part d z.1 z.2.1 z.2.2) := by
  apply continuous_pi
  intro e
  simp only [part]
  split_ifs <;> fun_prop

def boltz (g : GaugeGroup) (l : Size) (d : ℕ) (β : ℝ) : Triple (Configuration g l) :=
  ⟨fun z => (Real.exp (-β * energy d (part d z.1 z.2.1 z.2.2)) : ℂ),
    Complex.continuous_ofReal.comp (continuous_const.mul
      ((energy_continuous g l d).comp (part_cont g l d))).rexp⟩

theorem boltz_star (d : ℕ) (β : ℝ) (z : Configuration g l × Configuration g l × Configuration g l) :
    star (boltz g l d β z) = boltz g l d β z :=
  Complex.conj_ofReal _

end

end Rect
