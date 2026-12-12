import CoreGauss

/-! Frequency tests use angular frequencies and a centre μ. No factors of
2π in the exponential. A real test is sufficient for the estimates. -/
noncomputable section
namespace StressGap
open scoped ContDiff

def Rapid (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k j : ℕ, ∃ C : ℝ, ∀ x : ℝ, |x|^k * |iteratedDeriv j f x| ≤ C

def jetBound (f : ℝ → ℝ) (d : ℕ) (B : ℝ) : Prop :=
  ∀ k ≤ d, ∀ j ≤ d, ∀ x : ℝ, |x|^k * |iteratedDeriv j f x| ≤ B

def pairing (F : Slice) (μ p : ℝ) (f : ℝ → ℝ) : ℂ :=
  ∫ s : ℝ, F s (p : ℂ) * Complex.exp (-Complex.I * (μ : ℂ) * s) *
    (∫ x : ℝ, Complex.exp (-Complex.I * (s : ℂ) * x) * (f x : ℂ))

def UniformOrder (F : Slice) (μ : ℝ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ p : ℝ, |p| ≤ μ → ∀ f : ℝ → ℝ, Rapid f →
    ∀ B : ℝ, 0 ≤ B → jetBound f d B → ‖pairing F μ p f‖ ≤ C * B

/-- A version of distributional support tested by equality near the two
closed frequency regions. x is measured relative to μ. -/
def Supported (F : Slice) (μ a : ℝ) : Prop :=
  ∀ p : ℝ, |p| ≤ μ → ∀ f g : ℝ → ℝ, Rapid f → Rapid g →
    (∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ,
      (μ + x ≤ a - |p| + δ ∨ 3 * μ - δ ≤ μ + x) → f x = g x) →
    pairing F μ p f = pairing F μ p g

end StressGap
