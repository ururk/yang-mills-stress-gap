import RectBase

/-! Sign gauge fields with values in the additive group of order two.
The exponent of the nontrivial plaquette weight is the number of faces
on which the oriented coboundary is nonzero. -/
noncomputable section
namespace Signs
open YangMills (Axis Directions)
open Rect (Site Size)
open scoped Classical WilsonCut

abbrev Links (l : Size) := (Site l × Axis) → ZMod 2
abbrev Pattern (l : Size) := (Site l × Directions) → ZMod 2

def curl {l : Size} (a : Links l) (x : Site l) (i j : Axis) :=
  a (x,i) + a (x + Pi.single i 1,j) - a (x + Pi.single j 1,i) - a (x,j)

def flux (l : Size) : Links l →+ Pattern l where
  toFun a p := curl a p.1 p.2.val.1 p.2.val.2
  map_zero' := by ext p; simp [curl]
  map_add' := by intro a b; funext p; simp only [curl,Pi.add_apply]; abel

def weight {l : Size} (z : ℝ) (b : Pattern l) : ℝ :=
  ∏ p, if b p = 0 then 1 else z

def partition (l : Size) (z : ℝ) : ℝ :=
  (∑ a : Links l, weight z (flux l a)) / (Fintype.card (Links l) : ℝ)

end Signs
