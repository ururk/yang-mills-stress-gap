import OrbitLoss
import OrbitCutoff
import OrbitPins
import OrbitFold

/-! The bounded loss of the two physical sections is a continuous
gauge-invariant observable of the original Wilson configuration. -/
noncomputable section
namespace Orbit
open YangMills (GaugeGroup)
open MeasureTheory Slice
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) (h : ℕ+) (i : Fin 4)

def observable (U : Rect.Configuration g (shape h i)) :=
  loss (prior μ h i) (amplitude μ β h i)
    (Rect.view h.val (1 : Fin 2) U) (Rect.view h.val (0 : Fin 2) U)

private theorem view_cont {l : Rect.Size} (d : ℕ) (j : Fin 2) :
    Continuous (Rect.view (g:=g) (l:=l) d j) := by
  apply continuous_pi
  intro e
  exact continuous_apply (e.1 + Rect.center l d j, e.2)

private theorem view_act {l : Rect.Size} (d : ℕ) (j : Fin 2)
    (σ : Rect.Site l → g.image) (U : Rect.Configuration g l) :
    Rect.view d j (act σ U) =
      act (fun x => σ (x + Rect.center l d j)) (Rect.view d j U) := by
  funext e
  simp only [Rect.view, act, tip]
  rw [add_right_comm e.1 (Rect.center l d j)]

variable [μ.IsHaarMeasure]

theorem obs_cont : Continuous (observable μ β h i) := by
  let V := fun U : Rect.Configuration g (shape h i) =>
    (Rect.view h.val (1:Fin 2) U, Rect.view h.val (0:Fin 2) U)
  have hc : Continuous V :=
    (view_cont h.val 1).prodMk (view_cont h.val 0)
  have he : observable μ β h i =
      Function.uncurry (loss (prior μ h i) (amplitude μ β h i)) ∘ V := rfl
  rw [he]
  exact (loss_cont (state μ β h i)).comp hc

theorem obs_bounds (U : Rect.Configuration g (shape h i)) :
    0 ≤ observable μ β h i U ∧ observable μ β h i U ≤ 1 :=
  loss_bounds (state μ β h i) _ _

theorem physical :
    risk (prior μ h i) (amplitude μ β h i) = expect μ β (observable μ β h i) := by
  refine physical_joint μ β h (shape_time h i)
    (A := loss (prior μ h i) (amplitude μ β h i)) (loss_cont (state μ β h i)) ?_
  intro x x' y y' hx hy
  have he : amplitude μ β h i x y = amplitude μ β h i x' y' := wave_local μ β h hx hy
  simp only [loss, he, row_local μ β h i x x' hx, row_local μ β h i y y' hy]

theorem obs_act (σ : Rect.Site (shape h i) → g.image) (U : Rect.Configuration g (shape h i)) :
    observable μ β h i (act σ U) = observable μ β h i U := by
  have hi : Invariant (amplitude μ β h i) := amplitude_act μ β h i
  simp only [observable, loss, view_act, prior, amplitude_act μ β h i,
    row_invariant (μ:=μ) hi]

end Orbit
