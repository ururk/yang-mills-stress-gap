import OrbitAction
import OrbitLift

/-! Independent local gauge symmetries of the pinned densities and
of the unpinned two-section amplitude at every coupling. -/
noncomputable section
namespace Orbit
open MeasureTheory Slice
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] (β : ℝ) (h : ℕ+) (i : Fin 4)

theorem pin_move (σ τ : Rect.Site (shape h i) → g.image)
    {s t : Finset (Edges h i)} (hs : s ⊆ boundary h i) (ht : t ⊆ boundary h i)
    (z : Values g h i) :
    pin μ (joint (amplitude μ β h i)) s t (move σ τ z) =
    pin μ (joint (amplitude μ β h i)) s t z := by
  have eqn := pin_physical μ β h _ (shape_time h i) s t
    (fun e he => (mem_boundary h i e).mp (hs he))
    (fun e he => (mem_boundary h i e).mp (ht he))
  unfold amplitude kernel prior
  rw [eqn,eqn]
  let f (U : Rect.Configuration g (shape h i)) :=
    Real.exp (-β * Rect.wilsonEnergy (freeze h s t (move σ τ z) U))
  have hf : Continuous f :=
    (continuous_const.mul (pinned_cont h s t (move σ τ z))).rexp
  have mp := act_mp μ (extend h σ τ)
  have he := integral_map (μ := prior μ h i) mp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [mp.map_eq] at he
  apply congrArg (· / Rect.normalizer μ (shape h i) β)
  refine he.trans ?_
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [f, freeze_move h i σ τ s t hs ht, energy]

omit [μ.IsHaarMeasure] in
theorem full_pin (z : Values g h i) :
    pin μ (joint (amplitude μ β h i)) (boundary h i) (boundary h i) z =
      joint (amplitude μ β h i) z := by
  have he (w : Values g h i) :
      joint (amplitude μ β h i) (mix (boundary h i) (boundary h i) z w) =
      joint (amplitude μ β h i) z := by
    apply congrArg (· ^ 2)
    apply wave_local μ β h
    · intro e hg
      simp [mix,WilsonCut.splice,(mem_boundary h i e).mpr hg]
    · intro e hg
      simp [mix,WilsonCut.splice,(mem_boundary h i e).mpr hg]
  simp [pin,he]

theorem joint_move (σ τ : Rect.Site (shape h i) → g.image) (z : Values g h i) :
    joint (amplitude μ β h i) (move σ τ z) = joint (amplitude μ β h i) z := by
  rw [← full_pin μ β h i, pin_move μ β h i σ τ (le_refl _) (le_refl _),full_pin]

theorem amplitude_act (σ τ : Rect.Site (shape h i) → g.image)
    (x y : Rect.Configuration g (shape h i)) :
    amplitude μ β h i (act σ x) (act τ y) = amplitude μ β h i x y := by
  have hp := (state μ β h i).pos
  exact (sq_eq_sq₀ (hp _ _).le (hp _ _).le).mp (joint_move μ β h i σ τ (x,y))

end Orbit
