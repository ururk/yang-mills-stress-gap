import SignFamily
import SignGeometry

/-! The pullback changes only the lattice data. Transport the filtered
curvature sectors through the normalized equivariant Lie identification. -/
noncomputable section
namespace Signs
open MeasureTheory Filter
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

/-- The entire existential conclusion of the OMA problem for one group. -/
def Solves (g : GaugeGroup) : Prop :=
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory

variable {g h : GaugeGroup} (π : g.image →* h.image) (μ : Measure g.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] {c : ℝ} {C : WilsonFamily h}

theorem transport (A : Frame π) (hp : Function.Surjective π)
    (W : WilsonRegularity (pull π μ c C))
    (hm : ∀ (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
      (x : Fin n → Site (C.period p * C.denominator N)),
      (pull π μ c C).finiteMoment N p v x = C.finiteMoment N p v x)
    {order : ℕ → ℕ} (ho : StrictMono order) (T : Hierarchy C)
    (hT : T.Properties order) (hB : HasCurvatureFieldContent T)
    (hS : HasTranslationStressTensor T) (hG : PositiveFiniteMassGap T.theory) :
    Solves g := by
  refine ⟨_, W, order, ho, lift π μ c T, ?_, ?_, hS, hG⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro n v t
      obtain ⟨he,row,hr,hr'⟩ := hT.wilson n v t
      refine ⟨he,row,?_,hr'⟩
      intro p hs
      apply (hr p hs).congr'
      filter_upwards with N
      unfold WilsonFamily.smear
      refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
      intro x _
      exact congrArg₂ (· * ·) rfl (hm N p v x).symm
    · have R := hT.reconstruction
      exact ⟨R.wightman,R.faithful,R.injective,R.acts,R.covers,R.represents,R.normalized,
        R.fullSupport,R.permutation,R.smooth,R.characterContinuity,R.mixture,R.analytic,
        R.root,R.boundary⟩
    · exact ⟨hT.ope.coefficients,hT.ope.remainder⟩
    · refine ⟨hT.nonfree.centered, ?_, ?_, hT.nonfree.excludes⟩
      · rw [A.rank]
        exact hT.nonfree.amplitudePositive
      · rw [A.rank]
        exact hT.nonfree.shortDistance
  · obtain ⟨B,sector,had,hF⟩ := hB
    exact ⟨A.coordinates B,sector,fun d p =>
      (had d p).trans (A.admissible hp B d p).symm,hF⟩

end Signs
