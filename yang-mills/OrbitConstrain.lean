import OrbitAction
import OrbitCondition
import OrbitLift

/-! Haar changes of variables send every fixable boundary assignment
to the identity. Gauge-invariant expectations therefore do not depend
on the values prescribed on these coordinates. -/
noncomputable section
namespace Orbit
open MeasureTheory Slice
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} {l : Rect.Size} (μ : Measure g.image)
  [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem move_mp (σ τ : Rect.Site l → g.image) :
    MeasurePreserving (move σ τ) (law (Rect.Edge l) μ) (law (Rect.Edge l) μ) :=
  (act_mp μ σ).prod (act_mp μ τ)

variable {T : Finset (Rect.Edge l)}

theorem pin_identity (ht : Fixable T) {f : Pair (Rect.Edge l) g.image → ℝ}
    (hf : Continuous f) (hi : ∀ σ τ z, f (move σ τ z) = f z)
    (z : Pair (Rect.Edge l) g.image) :
    pin μ f T T z = pin μ f T T (1,1) := by
  obtain ⟨σ,hσ⟩ := ht g.image z.1
  obtain ⟨τ,hτ⟩ := ht g.image z.2
  have hm := move_mp μ σ τ
  have hc : Continuous (fun w => f (mix T T (1,1) w)) :=
    hf.comp ((mix_cont T T).comp (continuous_const.prodMk continuous_id))
  have he := integral_map (μ := law (Rect.Edge l) μ)
    hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at he
  refine Eq.trans ?_ he.symm
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have hmix : mix T T (1,1) (move σ τ w) = move σ τ (mix T T z w) := by
    apply Prod.ext
    · funext e
      by_cases he : e ∈ T
      · simpa only [mix, WilsonCut.splice, move, act, he, if_true, Pi.one_apply] using
          (hσ e he).symm
      simp [mix, WilsonCut.splice, move, act, he]
    · funext e
      by_cases he : e ∈ T
      · simpa only [mix, WilsonCut.splice, move, act, he, if_true, Pi.one_apply] using
          (hτ e he).symm
      simp [mix, WilsonCut.splice, move, act, he]
  exact ((congrArg f hmix).trans (hi σ τ _)).symm

theorem fix_integral (ht : Fixable T) {f : Pair (Rect.Edge l) g.image → ℝ}
    (hf : Continuous f) (hi : ∀ σ τ z, f (move σ τ z) = f z)
    (u : Pair (Rect.Edge l) g.image) :
    (∫ z, f z ∂law (Rect.Edge l) μ) = ∫ w, f (mix T T u w) ∂law (Rect.Edge l) μ :=
  constrain μ T hf (fun z z' =>
    (pin_identity μ ht hf hi z).trans (pin_identity μ ht hf hi z').symm) u

theorem fix_single (ht : Fixable T) {f : Rect.Configuration g l → ℝ}
    (hf : Continuous f) (hi : ∀ σ x, f (act σ x) = f x) (u : Rect.Configuration g l) :
    (∫ x, f x ∂(Rect.prior g l μ)) =
    ∫ x, f (WilsonCut.splice (· ∈ T) x u) ∂(Rect.prior g l μ) := by
  let ν := Rect.prior g l μ
  let F (x : Rect.Configuration g l) := f (WilsonCut.splice (· ∈ T) x u)
  have he := fix_integral μ ht (f := fun z => f z.1) (hf.comp continuous_fst)
    (fun σ _ z => hi σ z.1) (u,u)
  change (∫ z, f z.1 ∂ν.prod ν) = ∫ z, F z.1 ∂ν.prod ν at he
  simpa only [integral_fun_fst, probReal_univ, one_smul] using he

end Orbit
