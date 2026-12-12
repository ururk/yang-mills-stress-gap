import SeamFaces

/-! The real reflection form and its normalized exponential curve. -/
noncomputable section
namespace Mirror
open MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut

section
variable {X : Type}

def Local (r : X → X → Prop) (F : X → ℝ) : Prop :=
  ∀ U V, r U V → F U = F V

variable [MeasurableSpace X]

def form (μ : Measure X) (W : X → ℝ) (θ : X → X) (F G : X → ℝ) :=
  ∫ x, W x * (F x * G (θ x)) ∂μ

structure RP [TopologicalSpace X] (μ : Measure X) (W : X → ℝ)
    (θ : X → X) (r : X → X → Prop) : Prop where
  cont : Continuous θ
  symm : ∀ {F G}, Continuous F → Continuous G → Local r F → Local r G →
    form μ W θ F G = form μ W θ G F
  pos : ∀ {F}, Continuous F → Local r F → 0 ≤ form μ W θ F F

def unitVec (μ : Measure X) (W : X → ℝ) (θ : X → X) (A : X → ℝ) (s : ℝ) (x : X) :=
  Real.exp (s * A x) / Real.sqrt (Seam.tilt μ W A (A ∘ θ) s s)

def centered (μ : Measure X) (W : X → ℝ) (θ : X → X) (A : X → ℝ) (s : ℝ)
    (F : X → ℝ) (x : X) :=
  (F x - Seam.tiltMean μ W A (A ∘ θ) s s F) * unitVec μ W θ A s x

end

variable {g : GaugeGroup} {l : Rect.Size}

def agree (U V : Rect.Configuration g l) := ∀ e, ¬Rect.pos (Rect.mirror e) → U e = V e

def shift (b : Rect.Site l) (U : Rect.Configuration g l) : Rect.Configuration g l :=
  fun e => U (e.1 + b, e.2)

def offset (l : Rect.Size) (h : ℕ) : Rect.Site l := Pi.single timeAxis ↑(h - 2 : ℕ)

def reflect (h : ℕ) (U : Rect.Configuration g l) :=
  shift (-(offset l h)) (Rect.timeMirrorLinks (shift (offset l h) U))

def side (h : ℕ) (U V : Rect.Configuration g l) :=
  agree (shift (offset l h) U) (shift (offset l h) V)

end Mirror
