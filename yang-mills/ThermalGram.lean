import ThermalQuadrature

/-! Positivity from a common integration over the middle of a strip.
For a marked strip, reflection exchanges the boundary states. -/

noncomputable section
namespace Thermal
open MeasureTheory
open scoped ComplexOrder

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Each boundary state gives a vector in the same interior L² space. -/
theorem of_gram [CompactSpace Z] (K : Kernel X) (ν : Measure Z) [IsFiniteMeasure ν]
    (w : X → Z → ℂ) (hw : ∀ x, Continuous (w x))
    (hK : ∀ x y, K (x,y) = ∫ z, star (w x z) * w y z ∂ν) : Positive K := by
  intro ι _ x
  let f (i : ι) : C(Z, ℂ) := ⟨w (x i), hw (x i)⟩
  let v (i : ι) := ContinuousMap.toLp 2 ν ℂ (f i)
  have he : Matrix.of (fun i j => K (x i, x j)) = Matrix.gram ℂ v := by
    ext i j
    rw [Matrix.of_apply, hK, Matrix.gram_apply]
    unfold v
    rw [MeasureTheory.ContinuousMap.inner_toLp]
    apply integral_congr_ae
    filter_upwards with z
    exact mul_comm _ _
  rw [he]
  exact Matrix.posSemidef_gram ℂ v

/-- A measure-preserving change of variables gives Hermitian symmetry. -/
theorem of_reflection (M : Kernel X) (ν : Measure Z) (R : Z → Z)
    (hR : MeasurePreserving R ν ν) (F : X → X → Z → ℂ)
    (hF : ∀ x y, Continuous (F x y))
    (href : ∀ x y z, star (F y x (R z)) = F x y z)
    (hM : ∀ x y, M (x,y) = ∫ z, F x y z ∂ν) : Symmetric M := by
  intro x y
  have he := integral_map (μ := ν) hR.measurable.aemeasurable (hF y x).aestronglyMeasurable
  rw [hR.map_eq] at he
  rw [hM, hM, he, Complex.star_def, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ (href x y))

end Thermal
