import Mathlib

/-! A two-parameter change of weight and its normalized covariance. -/
noncomputable section
namespace Seam
open MeasureTheory

variable {X : Type} [MeasurableSpace X] (μ : Measure X) (W A B : X → ℝ) (s t : ℝ)

def tilt : ℝ := ∫ x, W x * Real.exp (s * A x + t * B x) ∂μ

def tiltMean (f : X → ℝ) : ℝ :=
  (∫ x, W x * Real.exp (s * A x + t * B x) * f x ∂μ) / tilt μ W A B s t

def mixed : ℝ :=
  tiltMean μ W A B s t (A * B) - tiltMean μ W A B s t A * tiltMean μ W A B s t B

end Seam
