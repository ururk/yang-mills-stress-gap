import Mathlib

/-! Temporal Gaussian localization at angular frequency μ.
The second argument of F is a complex spatial frequency. -/
noncomputable section
namespace StressGap

abbrev Slice := ℝ → ℂ → ℂ

def kernel (μ : ℝ) (N : ℕ) (s : ℝ) : ℂ :=
  Complex.exp (-(s : ℂ)^2 / (2 * (N : ℂ)) - Complex.I * (μ : ℂ) * s)

def gauss (F : Slice) (μ : ℝ) (N : ℕ) (p : ℂ) : ℂ :=
  ∫ s : ℝ, F s p * kernel μ N s

end StressGap
