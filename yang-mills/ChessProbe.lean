import BondMixed
import BondCancel

/-! A test for a plaquette assembled from horizontal links taken from
opposite replicas. Its dependence is confined to four vertices. -/
noncomputable section
namespace Chess
open YangMills (GaugeGroup Axis Directions)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

def dir (a : Axis) (ha : 0 < a) : Directions := ⟨(0,a),ha⟩

def mixed (k : ℝ) (a : Axis) (ha : 0 < a) (x : Rect.Site l)
    (P : Rect.Edge l → Prop) (z : Bond.Twins g l) :=
  Real.exp (1 - k * Seam.observable (x,dir a ha) (Bond.flipAt P z).1)

def vertices (x : Rect.Site l) (a : Axis) : Finset (Rect.Site l) :=
  {x, x + Pi.single (0:Axis) 1, x + Pi.single a 1,
    x + Pi.single (0:Axis) 1 + Pi.single a 1}

theorem mixed_cont (k : ℝ) (a : Axis) (ha : 0 < a) (x : Rect.Site l)
    (P : Rect.Edge l → Prop) : Continuous (mixed (g:=g) k a ha x P) :=
  (continuous_const.sub (continuous_const.mul
    ((Seam.observable_cont g (x,dir a ha)).comp (WilsonCut.splice_continuous P)))).rexp

end Chess
