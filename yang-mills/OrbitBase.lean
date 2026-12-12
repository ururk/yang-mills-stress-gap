import SliceMeanTarget
import SliceScale

/-! Gauge transformations on the rectangular lattice and the condition
for fixing an arbitrary collection of links to the identity. -/
noncomputable section
namespace Orbit
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {l : Rect.Size}

def tip (e : Rect.Edge l) : Rect.Site l := e.1 + Pi.single e.2 1

def act {X : Type} [Group X] (σ : Rect.Site l → X) (x : Rect.Edge l → X) (e : Rect.Edge l) :=
  σ e.1 * x e * (σ (tip e))⁻¹

def Fixable (T : Finset (Rect.Edge l)) : Prop :=
  ∀ (X : Type) [Group X] (x : Rect.Edge l → X), ∃ σ : Rect.Site l → X,
    ∀ e ∈ T, act σ x e = 1

end Orbit
