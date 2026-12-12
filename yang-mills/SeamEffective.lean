import SeamCorners
import SeamTilt
import SeamWilson

/-! The cost of removing one transfer is the negative logarithm of its
kernel. This formulation integrates out the interior of each strip. -/
noncomputable section
namespace Seam
open Thermal MeasureTheory
open scoped ComplexOrder

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {K : Kernel X}

theorem effective (hk : ∀ x y, 0 < K (x,y)) (h : ℕ) [NeZero h] :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ t ∈ Set.Ioo (0:ℝ) 1,
      interaction μ K h =
        mixed (Measure.pi (fun _ : Fin (2*h) => μ)) (weight K (2*h))
          (cost K (firstCut h)) (cost K (secondCut h)) s t := by
  obtain ⟨s,hs,t,ht,he⟩ := rectangle (Measure.pi (fun _ : Fin (2*h) => μ))
    (weight_cont K (2*h)) (weight_pos hk (2*h)) (cost_cont hk (firstCut h))
    (cost_cont hk (secondCut h))
  obtain ⟨h₀,h₁,h₂,h₃⟩ := corners μ hk h
  rw [h₀,h₁,h₂,h₃] at he
  refine ⟨s,hs,t,ht,?_⟩
  unfold interaction
  linarith

end Seam
