import Mathlib

/-! Replacing a fixed collection of coordinates by the corresponding coordinates
of an independent sample preserves the finite product probability law. -/

noncomputable section
namespace WilsonCut
open MeasureTheory
open scoped Classical

variable {I X : Type*}

def splice (p : I → Prop) (U V : I → X) : I → X :=
  fun i => if p i then V i else U i

theorem splice_continuous [TopologicalSpace X] (p : I → Prop) :
    Continuous (fun z : (I → X) × (I → X) => splice p z.1 z.2) := by
  apply continuous_pi
  intro i
  by_cases h : p i
  · simpa only [splice, if_pos h, Function.comp_def] using (continuous_apply i).comp
      (continuous_snd : Continuous (Prod.snd : (I → X) × (I → X) → I → X))
  · simpa only [splice, if_neg h, Function.comp_def] using (continuous_apply i).comp
      (continuous_fst : Continuous (Prod.fst : (I → X) × (I → X) → I → X))

theorem resample [Fintype I] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (p : I → Prop) :
    MeasurePreserving (fun z : (I → X) × (I → X) => splice p z.1 z.2)
      ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : I => μ))
      (Measure.pi fun _ : I => μ) := by
  let pick (i : I) (z : X × X) := if p i then z.2 else z.1
  have hp (i : I) : MeasurePreserving (pick i) (μ.prod μ) μ := by
    by_cases h : p i
    · simp only [pick, if_pos h]
      exact measurePreserving_snd
    · simp only [pick, if_neg h]
      exact measurePreserving_fst
  exact (measurePreserving_pi (fun _ => μ.prod μ) (fun _ => μ) hp).comp
    (measurePreserving_arrowProdEquivProdArrow X X I (fun _ => μ) (fun _ => μ)).symm

end WilsonCut
