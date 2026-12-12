import CutHankel
import CommonGap
import TrainLimit

/-! Passage from the two-step difference on the torus to the one-step
difference in the continuum stress criterion. Physical time n starts at one. -/

noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson WilsonPair Filter MeasureTheory
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

def limitDelta (T : Hierarchy C) (n : ℕ) : ℝ :=
  delta (fun t => (sample T none (density T) (t-1)).re) n

theorem corr_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℕ × ℕ => corr C v x.2 (o x.1) n) (atTop.curry atTop)
      (𝓝 (sample T none (density T) (n-1)).re) := by
  have h := WilsonPair.point hf ho hc v (n-1)
  rw [hv] at h
  obtain ⟨row, hw, he⟩ := h
  have ht := PhaseChoice.iterated (f := fun k => raw C v (n-1) (o k)) he hw
  apply ((Complex.continuous_re.tendsto _).comp ht).congr
  intro x
  simp only [Function.comp_apply, corr, ← tick_raw, Nat.sub_add_cancel hn]

/-- The mesh limit is taken first at each sufficiently large physical period. -/
theorem delta_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℕ × ℕ => delta (corr C v x.2 (o x.1)) n) (atTop.curry atTop)
      (𝓝 (limitDelta T n)) := by
  have h₀ := corr_limit hf ho hc hv hn
  have h₂ := corr_limit hf ho hc hv (n := n+2) (by omega)
  have h₄ := corr_limit hf ho hc hv (n := n+4) (by omega)
  exact (h₀.sub h₂).sub (h₂.sub h₄)

/-- Factoring the two-step difference operator gives coefficients 1, 2, 1. -/
theorem delta_split (T : Hierarchy C) {n : ℕ} (hn : 1 ≤ n) :
    limitDelta T n =
      (diff (sample T none (density T)) (n-1)).re +
      2 * (diff (sample T none (density T)) n).re +
      (diff (sample T none (density T)) (n+1)).re := by
  simp only [limitDelta, delta, diff, Complex.sub_re, Nat.sub_add_cancel hn,
    show n-1+2 = n+1 by omega, show n+2-1 = n+1 by omega, show n+4-1 = n+3 by omega]
  ring

theorem delta_lower (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    {n : ℕ} (hn : 1 ≤ n) :
    (diff (sample T none (density T)) (n-1)).re ≤ limitDelta T n := by
  have hp (j : ℕ) : 0 ≤ (diff (sample T none (density T)) j).re := by
    rw [← mixtureD hr]
    exact integral_nonneg fun i => (density_moments P).shape.nonneg i j
  rw [delta_split T hn]
  linarith only [hp n, hp (n+1)]

end WilsonCut
