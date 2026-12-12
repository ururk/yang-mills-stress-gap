import PressureTrace

noncomputable section
namespace Cluster
open MeasureTheory Filter Thermal
open scoped Topology ComplexOrder

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- A common sequence of finite spectra for all the powers of the transfer. -/
theorem power_limit {K : Kernel X} (hK : Positive K) :
    ∃ (G : ℕ → Grid X) (a : ∀ k, (G k).ι → ℝ),
      (∀ k i, 0 ≤ a k i) ∧
      ∀ n : ℕ, 0 < n → Tendsto (fun k => ∑ i, a k i ^ n) atTop (𝓝 (partition μ K n)) := by
  obtain ⟨G, hG⟩ := grids X
  have hl := loop_limit μ (fun k => (G k).approx) (fun k => (G k).approx_measurable) hG
  refine ⟨G, fun k => ((G k).pos μ hK).isHermitian.eigenvalues,
    fun k => ((G k).pos μ hK).eigenvalues_nonneg, fun n hn => ?_⟩
  refine (hl (emptyWord K n)).congr' (Eventually.of_forall fun k => ?_)
  rw [(G k).empty_eq μ K n hn]
  let M := (G k).transfer μ K
  let hM := (G k).pos μ hK
  let V := star hM.isHermitian.eigenvectorUnitary
  let D := Unitary.conjStarAlgAut ℂ (Matrix (G k).ι (G k).ι ℂ) V
  have diagM : D M = diag hM.isHermitian.eigenvalues :=
    hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have transport : Matrix.trace (M^n) = Matrix.trace (D (M^n)) := by
    unfold D
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  change (Matrix.trace (M^n)).re = _
  rw [transport, map_pow, diagM]
  simpa only [Nat.mul_one, pow_one] using trace_plain hM.isHermitian.eigenvalues n 1

end Cluster
