import CountMixed
import CountVariation

/-! Along the direction of transfer, the absolute second difference of a
mixed real trace is bounded by the mean of the two diagonal differences.
Only the three sampled positions must avoid the coincident insertion. -/
noncomputable section
namespace Count
open Thermal MeasureTheory Filter Finset
open scoped Topology ComplexOrder

variable {H n : ℕ} {ι : Type} [Fintype ι]

private theorem pair_curve (a : ι → ℝ) (w : ι → ι → ℝ)
    (hn : 1 ≤ n) (hH : n + 3 ≤ H) :
    curvature (pair H a w) n =
      ∑ i, ∑ j, w i j * (a i ^ (H-n-3) * a j ^ (n-1) * (a i-a j)^2) := by
  unfold curvature pair
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show H-1-n = H-n-3+2 by omega, show H-1-(n+1) = H-n-3+1 by omega,
    show H-1-(n+2) = H-n-3 by omega, show n+1-1 = n-1+1 by omega,
    show n+2-1 = n-1+2 by omega, pow_add, pow_add, pow_add, pow_add]
  ring

private theorem entry_bound (u v : ℂ) :
    2 * |(u * star v).re| ≤ ‖u‖^2 + ‖v‖^2 := by
  have ht := Complex.abs_re_le_norm (u * star v)
  rw [norm_mul,norm_star] at ht
  nlinarith only [ht,sq_nonneg (‖u‖-‖v‖)]

private theorem pair_majorant (a : ι → ℝ) (M R : Matrix ι ι ℂ)
    (ha : ∀ i, 0 ≤ a i) (hn : 1 ≤ n) (hH : n+3 ≤ H) :
    2 * |curvature (pair H a (fun i j => (M i j * star (R i j)).re)) n| ≤
      curvature (pair H a (weights M)) n + curvature (pair H a (weights R)) n := by
  rw [pair_curve _ _ hn hH, pair_curve _ _ hn hH, pair_curve _ _ hn hH]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
    (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
    (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have ht : 0 ≤ a i ^ (H-n-3) * a j ^ (n-1) * (a i-a j)^2 :=
    mul_nonneg (mul_nonneg (pow_nonneg (ha i) _) (pow_nonneg (ha j) _)) (sq_nonneg _)
  rw [abs_mul,abs_of_nonneg ht,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (entry_bound _ _) ht

private theorem matrix_majorant [DecidableEq ι] {K M R : Matrix ι ι ℂ}
    (hk : K.PosSemidef) (hm : M.IsHermitian) (hr : R.IsHermitian)
    (hn : 1 ≤ n) (hH : n+3 ≤ H) :
    2 * |curvature (fun j => (Matrix.trace (K^(H-1-j)*M*K^(j-1)*R)).re) n| ≤
      curvature (fun j => (Matrix.trace (K^(H-1-j)*M*K^(j-1)*M)).re) n +
      curvature (fun j => (Matrix.trace (K^(H-1-j)*R*K^(j-1)*R)).re) n := by
  let V := star hk.isHermitian.eigenvectorUnitary
  let D := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) V
  let a := hk.isHermitian.eigenvalues
  have ha : ∀ i, 0 ≤ a i := hk.eigenvalues_nonneg
  have diagK : D K = diag a := hk.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have herm {X : Matrix ι ι ℂ} (hx : X.IsHermitian) : (D X).IsHermitian := by
    apply Matrix.isHermitian_iff_isSelfAdjoint.mpr
    show star (D X) = D X
    rw [← map_star, hx.star_eq]
  have transport (X : Matrix ι ι ℂ) : Matrix.trace X = Matrix.trace (D X) := by
    unfold D
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have row (X Y : Matrix ι ι ℂ) (j : ℕ) :
      (Matrix.trace (K^(H-1-j)*X*K^(j-1)*Y)).re =
      (Matrix.trace ((diag a)^(H-1-j)*D X*(diag a)^(j-1)*D Y)).re := by
    rw [transport]
    simp only [map_mul,map_pow,diagK]
  rw [funext (row M R), funext (row M M), funext (row R R),
    funext (trace_mixed a _ _ (herm hr) H), funext (trace_pair a (herm hm) H),
    funext (trace_pair a (herm hr) H)]
  exact pair_majorant a (D M) (D R) ha hn hH

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {K M R : Kernel X}

theorem mixed_majorant (hk : Positive K) (hm : Symmetric M) (hr : Symmetric R)
    (hn : 1 ≤ n) (hH : n+3 ≤ H) :
    2 * |curvature (fun j => loop μ id (mixedWord K M R H j)) n| ≤
      curvature (fun j => loop μ id (pairWord K M H j)) n +
      curvature (fun j => loop μ id (pairWord K R H j)) n := by
  obtain ⟨G,hG⟩ := grids X
  have hl := loop_limit μ (fun k => (G k).approx) (fun k => (G k).approx_measurable) hG
  have hc (A B : Kernel X) :
      Tendsto (fun k => curvature (fun j => loop μ (G k).approx (mixedWord K A B H j)) n)
        atTop (𝓝 (curvature (fun j => loop μ id (mixedWord K A B H j)) n)) :=
    ((hl _).sub (hl _)).sub ((hl _).sub (hl _))
  refine le_of_tendsto_of_tendsto ((hc M R).abs.const_mul 2)
    ((hc M M).add (hc R R)) (Eventually.of_forall fun k => ?_)
  simp only [mixed_eq μ (G k)]
  exact matrix_majorant ((G k).pos μ hk) ((G k).herm μ hm) ((G k).herm μ hr) hn hH

end Count
