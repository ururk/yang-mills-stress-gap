import OrbitBase

/-! Conditioning on a common set of coordinates. A constant pinned
integral permits any fixed assignment. Further pins then act on the
remaining coordinates, with the first assignment taking precedence. -/
noncomputable section
namespace Orbit
open MeasureTheory Slice

variable {I X : Type}

section
variable [Fintype I] [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : Finset I) {f : Pair I X → ℝ}

theorem constrain (hf : Continuous f) (h : ∀ z z', pin μ f T T z = pin μ f T T z')
    (u : Pair I X) :
    (∫ z, f z ∂law I μ) = ∫ w, f (mix T T u w) ∂law I μ := by
  calc
    _ = ∫ z, pin μ f T T z ∂law I μ := (pin_integral μ hf T T).symm
    _ = ∫ _z, pin μ f T T u ∂law I μ := integral_congr_ae (ae_of_all _ fun z => h z u)
    _ = pin μ f T T u := by simp
    _ = _ := rfl

theorem constrain_one (hf : Continuous f) (h : ∀ z, pin μ f T T z = 1) (u : Pair I X) :
    (∫ z, f z ∂law I μ) = 1 ∧ (∫ w, f (mix T T u w) ∂law I μ) = 1 :=
  ⟨(constrain μ T hf (fun z z' => (h z).trans (h z').symm) u).trans (h u), h u⟩

end

variable [DecidableEq I]

theorem mix_union (T s t : Finset I) (u z w : Pair I X) :
    mix T T u (mix s t z w) = mix (T ∪ s) (T ∪ t) (mix T T u z) w := by
  apply Prod.ext
  · funext i
    by_cases h : i ∈ T <;> by_cases hi : i ∈ s <;> simp [mix, WilsonCut.splice, h, hi]
  · funext i
    by_cases h : i ∈ T <;> by_cases hi : i ∈ t <;> simp [mix, WilsonCut.splice, h, hi]

theorem pin_union [Fintype I] [MeasurableSpace X] (μ : Measure X)
    (f : Pair I X → ℝ) (T s t : Finset I) (u z : Pair I X) :
    pin μ (fun w => f (mix T T u w)) s t z =
      pin μ f (T ∪ s) (T ∪ t) (mix T T u z) := by
  simp only [pin, mix_union]

theorem infer_pins (T S : Finset I) {f : Pair I X → ℝ} (ht : T ⊆ S)
    (hf : ∀ z w, f (mix S S z w) = f z) (u z w : Pair I X) :
    f (mix T T u (mix (S \ T) (S \ T) z w)) = f (mix T T u z) := by
  rw [mix_union, Finset.union_sdiff_of_subset ht, hf]

end Orbit
