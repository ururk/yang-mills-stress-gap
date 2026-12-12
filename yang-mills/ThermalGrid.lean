import Mathlib

/-! Finite measurable approximations on a compact metrizable space. -/

noncomputable section

open MeasureTheory TopologicalSpace Filter
open scoped Topology

namespace Thermal

structure Grid (X : Type) [MeasurableSpace X] where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  cell : X → ι
  site : ι → X
  meas : ∀ i, MeasurableSet (cell ⁻¹' {i})

attribute [instance] Grid.fin Grid.dec

namespace Grid

variable {X : Type} [MeasurableSpace X] (G : Grid X) (μ : Measure X)

def mass (i : G.ι) : ℝ := μ.real (G.cell ⁻¹' {i})

theorem mass_nonneg (i : G.ι) : 0 ≤ G.mass μ i := measureReal_nonneg

theorem approx_measurable : Measurable (fun x => G.site (G.cell x)) := by
  intro s _
  have h : (fun x => G.site (G.cell x)) ⁻¹' s =
      ⋃ i ∈ G.site ⁻¹' s, G.cell ⁻¹' {i} := by
    ext x
    simp
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun i _ => G.meas i)

theorem integral [IsProbabilityMeasure μ] (f : G.ι → ℂ) :
    (∫ x, f (G.cell x) ∂μ) = ∑ i, (G.mass μ i : ℂ) * f i := by
  let g (i : G.ι) := (G.cell ⁻¹' {i}).indicator (fun _ : X => f i)
  have he : (fun x => f (G.cell x)) = fun x => ∑ i, g i x := by
    funext x
    simp [g, Set.indicator, Set.mem_preimage]
  have hi (i : G.ι) : Integrable (g i) μ :=
    (integrable_const (f i)).indicator (G.meas i)
  rw [he, integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (integral_indicator_const (f i) (G.meas i)).trans Complex.real_smul

end Grid

/-- Disjointify a finite cover by open balls by giving priority to earlier centers. -/
private theorem small_grid (X : Type) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Grid X, ∀ x, dist (G.site (G.cell x)) x < ε := by
  classical
  obtain ⟨s, _, hs, hc⟩ := finite_cover_balls_of_compact (X := X) isCompact_univ hε
  let _ : Fintype s := hs.fintype
  let e := Fintype.equivFin s
  let site (i : Fin (Fintype.card s)) : X := (e.symm i).val
  let B (i : Fin (Fintype.card s)) := Metric.ball (site i) ε
  have hm (i) : MeasurableSet (B i) := Metric.isOpen_ball.measurableSet
  have hall (x : X) : ∃ i, x ∈ disjointed B i := by
    rw [← Set.mem_iUnion, iUnion_disjointed]
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨e ⟨y, hy⟩, by simpa [B, site] using hxy⟩
  choose cell hcell using hall
  have hpre (i) : cell ⁻¹' {i} = disjointed B i := by
    ext x
    change cell x = i ↔ _
    constructor
    · rintro rfl
      exact hcell x
    · intro hx
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_disjointed B hne) (hcell x) hx
  have hmeas (i) : MeasurableSet (cell ⁻¹' {i}) := by
    rw [hpre]
    exact disjointedRec (fun _ _ ht => MeasurableSet.diff ht (hm _)) (hm i)
  refine ⟨{ ι := Fin (Fintype.card s), cell := cell, site := site, meas := hmeas }, ?_⟩
  intro x
  exact (dist_comm x (site (cell x))) ▸ Metric.mem_ball.mp (disjointed_subset B _ (hcell x))

theorem grids (X : Type) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ G : ℕ → Grid X, ∀ x, Tendsto (fun k => (G k).site ((G k).cell x)) atTop (𝓝 x) := by
  let _ : MetricSpace X := metrizableSpaceMetric X
  choose G hG using fun k : ℕ => small_grid X (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨G, fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
    with k hk using (hG k x).trans hk

end Thermal
