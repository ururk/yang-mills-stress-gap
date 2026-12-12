import CommCausal

/-! Scalar formulation of the spatial integration of a translated test.
Only functionals whose values vanish outside a compact spatial set are needed. -/
noncomputable section
namespace StressGap
open YangMills MeasureTheory

def AdmitsSpatialAverage (f : YangMills.TestFunction) : Prop :=
  ∀ (X : Set Spacetime), IsCompact X → ∀ (s : ℝ) (Λ : YangMills.TestFunction →L[ℂ] ℂ),
    HasCompactSupport (fun x : Space => Λ (SchwartzMap.compSubConstCLM ℂ (join (s,x)) f)) →
    ∃ q : YangMills.TestFunction, Window X q ∧
      (∫ x : Space, Λ (SchwartzMap.compSubConstCLM ℂ (join (s,x)) f)) = Λ q

end StressGap
