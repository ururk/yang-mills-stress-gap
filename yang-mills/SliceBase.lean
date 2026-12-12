import MirrorTarget

/-! The positive square root of a two-slice density. The two copies
of the boundary are parametrized by the same probability space. -/
noncomputable section
namespace Slice
open MeasureTheory

variable {X : Type} [MeasurableSpace X]

def row (μ : Measure X) (v : X → X → ℝ) (x : X) :=
  Real.sqrt (∫ y, (v x y)^2 ∂μ)

def gram (μ : Measure X) (v : X → X → ℝ) (x z : X) :=
  ∫ y, v x y * v z y ∂μ

def purity (μ : Measure X) (v : X → X → ℝ) :=
  ∫ x, ∫ z, (gram μ v x z)^2 ∂μ ∂μ

def affinity (μ : Measure X) (v : X → X → ℝ) :=
  ∫ x, ∫ y, v x y * row μ v x * row μ v y ∂μ ∂μ

variable [TopologicalSpace X]

structure State (μ : Measure X) (v : X → X → ℝ) : Prop where
  cont : Continuous (Function.uncurry v)
  pos : ∀ x y, 0 < v x y
  symm : ∀ x y, v x y = v y x
  norm : (∫ x, ∫ y, (v x y)^2 ∂μ ∂μ) = 1

def wave (μ : Measure X) (K : Thermal.Kernel X) (x y : X) :=
  (K (x,y)).re / Real.sqrt (Thermal.partition μ K 2)

end Slice
