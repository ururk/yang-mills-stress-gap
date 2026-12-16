import BondRunning
import MirrorPositive
import MirrorForm

/-! Unit four-cubes on a periodic rectangular lattice. A face occurs four
times in our list of sixteen corners because its own two bits are ignored. -/
noncomputable section
namespace Chess
open MeasureTheory
open YangMills (Axis timeAxis GaugeGroup Directions)
open scoped Classical WilsonCut

abbrev Pattern (l : Rect.Size) := Rect.Site l → Bool
abbrev Bits := Axis → Bool

variable {l : Rect.Size} {g : GaugeGroup}

def side (a : Axis) (x : Rect.Site l) : Prop := (x a).val < (l a).val / 2

def reverse (a : Axis) (x : Rect.Site l) : Rect.Site l :=
  Function.update x a (-(x a) - 1)

def copy (a : Axis) (b : Bool) (s : Pattern l) : Pattern l :=
  fun x => if decide (side a x) = b then s x else s (reverse a x)

def shift (v : Rect.Site l) (s : Pattern l) : Pattern l := fun x => s (x + v)

def count (s : Pattern l) : ℝ := ∑ x : Rect.Site l, if s x then (1:ℝ) else 0

def corner (l : Rect.Size) (d : Directions) (b : Bits) : Rect.Site l :=
  fun a => if a = d.val.1 ∨ a = d.val.2 then 0 else if b a then 1 else 0

def cell (x : Rect.Site l) (U : Rect.Configuration g l) :=
  ∑ d : Directions, ∑ b : Bits, Seam.observable (x + corner l d b,d) U

def bill (s : Pattern l) (U : Rect.Configuration g l) :=
  ∑ x : Rect.Site l, if s x then cell x U else 0

def tilted (μ : Measure g.image) (β t : ℝ) (s : Pattern l) :=
  ∫ U, Real.exp (-β * Rect.wilsonEnergy U) * Real.exp (t * bill s U) ∂(Rect.prior g l μ)

def rot (l : Rect.Size) (π : Equiv.Perm Axis) : Rect.Site l ≃ Rect.Site (l ∘ π) :=
  (Equiv.piCongrLeft (fun a => ZMod (l a).val) π).symm

def spin (π : Equiv.Perm Axis) (s : Pattern l) : Pattern (l ∘ π) := s ∘ (rot l π).symm

end Chess
