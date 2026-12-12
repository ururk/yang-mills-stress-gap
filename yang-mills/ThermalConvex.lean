import ThermalKernel

/-!
The defect of the three unmarked partition functions is nonnegative.
For finite spectra it is a weighted sum of squared differences. Passing
to continuous kernels uses the same grids for all three lengths.
-/
noncomputable section
namespace Thermal
open MeasureTheory Filter
open scoped Topology ComplexOrder

theorem finite_defect {ι : Type} [Fintype ι] (x : ι → ℝ) :
    2 * ((∑ i, x i) * (∑ i, (x i)^3) - (∑ i, (x i)^2)^2) =
      ∑ i, ∑ j, x i * x j * (x i - x j)^2 := by
  have expand (a b : ℝ) :
      a * b * (a-b)^2 = a * b^3 + a^3 * b - 2 * (a^2 * b^2) := by ring
  simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem matrix_convex {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℂ} (hK : K.PosSemidef) (H : ℕ) :
    (Matrix.trace (K^(H*2))).re^2 ≤
      (Matrix.trace (K^H)).re * (Matrix.trace (K^(H*3))).re := by
  let V := star hK.isHermitian.eigenvectorUnitary
  let D := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) V
  let a := hK.isHermitian.eigenvalues
  have ha : ∀ i, 0 ≤ a i := hK.eigenvalues_nonneg
  have diagK : D K = diag a := hK.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have transport (X : Matrix ι ι ℂ) : Matrix.trace X = Matrix.trace (D X) := by
    unfold D
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have plain (k : ℕ) :
      (Matrix.trace (K^(H*k))).re = ∑ i, ((a i)^H)^k := by
    rw [transport, map_pow, diagK, trace_plain]
  have eZ : (Matrix.trace (K^H)).re = ∑ i, (a i)^H := by simpa using plain 1
  rw [eZ, plain 2, plain 3, ← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
  rw [finite_defect (fun i => (a i)^H)]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (ha i) H) (pow_nonneg (ha j) H)) (sq_nonneg _)

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

theorem log_convex {K : Kernel X} (hK : Positive K) {H : ℕ} (hH : 0 < H) :
    (partition μ K (H*2))^2 ≤ partition μ K H * partition μ K (H*3) := by
  obtain ⟨G, hG⟩ := grids X
  have hl := loop_limit μ (fun k => (G k).approx) (fun k => (G k).approx_measurable) hG
  have z := hl (emptyWord K H)
  have y := hl (emptyWord K (H*2))
  have u := hl (emptyWord K (H*3))
  apply le_of_tendsto_of_tendsto (y.pow 2) (z.mul u)
  refine Eventually.of_forall fun k => ?_
  simp only [(G k).empty_eq μ K H hH, (G k).empty_eq μ K (H*2) (by omega),
    (G k).empty_eq μ K (H*3) (by omega)]
  exact matrix_convex ((G k).pos μ hK) H

end Thermal
