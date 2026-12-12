import OrbitBase
import OrbitTree
import OrbitFold
import OrbitAction

/-! Gauge fixing on the full rectangular torus leaves the Wilson
normalizer unchanged, with one link fixed per nonroot vertex. -/
noncomputable section
namespace Orbit
open Finset MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut

theorem spanning (l : Rect.Size) :
    ∃ T : Finset (Rect.Edge l), Fixable T ∧ T.card + 1 = Fintype.card (Rect.Site l) := by
  obtain ⟨T,ht,hc,_⟩ := forest ((univ : Finset (Rect.Site l)).erase 0) (by simp)
  refine ⟨T,ht,?_⟩
  rw [hc, card_erase_add_one (mem_univ _), card_univ]

theorem normalizer_fix {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] (β : ℝ) {l : Rect.Size} {T : Finset (Rect.Edge l)} (ht : Fixable T) :
    Rect.normalizer μ l β = ∫ U : Rect.Configuration g l,
      Real.exp (-β * Rect.wilsonEnergy (clip T U)) ∂(Rect.prior g l μ) := by
  exact fix_single μ ht (f := fun U => Real.exp (-β * Rect.wilsonEnergy U))
    (continuous_const.mul (Rect.continuous_energy g l)).rexp
    (fun σ U => by simp only [energy σ U]) 1

end Orbit
