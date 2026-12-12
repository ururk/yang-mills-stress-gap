import SeamPair
import SeamMatrix

/-! A normalized connected correlation of two opposite cuts bounds
the purity drop in one direction. The comparison is dimension free. -/
noncomputable section
namespace Seam
open Thermal MeasureTheory Filter Real
open scoped Topology ComplexOrder

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

theorem overlap {K : Kernel X} (hk : Positive K) {h : ℕ} (hh : 0 < h) :
    (opened μ K (2*h))^4 ≤ (twice μ K h)^2 * partition μ K (2*(2*h)) := by
  rw [square μ hk, ← pow_mul]
  have hj : Positive (1 : Kernel X) := of_gram _ μ (fun _ _ => 1)
    (fun _ => continuous_const) (fun _ _ => by simp)
  obtain ⟨G,hG⟩ := grids X
  have hl := loop_limit μ (fun k => (G k).approx) (fun k => (G k).approx_measurable) hG
  have ho (n : ℕ) : Tendsto (fun k => approx μ (G k).approx K n) atTop
      (𝓝 (opened μ K n)) := hl (List.replicate (n-1) K ++ [(1 : Kernel X)])
  apply le_of_tendsto_of_tendsto ((ho (2*h)).pow 4)
    (((ho h).pow 4).mul (hl (emptyWord K (2*(2*h)))))
  refine Eventually.of_forall fun k => ?_
  simp only [grid, (G k).empty_eq μ K (2*(2*h)) (by omega)]
  exact matrix ((G k).pos μ hk) ((G k).pos μ hj) h hh

def ratio (K : Kernel X) (h : ℕ) :=
  twice μ K h * partition μ K (2*h) / (opened μ K (2*h))^2 - 1

def interaction (K : Kernel X) (h : ℕ) :=
  log (twice μ K h) - 2 * log (opened μ K (2*h)) + log (partition μ K (2*h))

theorem interaction_bound {K : Kernel X} (hk : Positive K) {h : ℕ} (hh : 0 < h)
    (hy : 0 < partition μ K (2*(2*h)))
    (hu : 0 < opened μ K (2*h)) (hv : 0 < opened μ K h) :
    2 * log (partition μ K (2*h)) - log (partition μ K (2*(2*h))) ≤
      2 * interaction μ K h := by
  have ho := overlap μ hk hh
  have ht : 0 < twice μ K h := by rw [square μ hk]; positivity
  have hl := log_le_log (by positivity) ho
  rw [log_mul (pow_pos ht 2).ne' hy.ne', log_pow, log_pow] at hl
  push_cast at hl
  unfold interaction
  linarith

theorem interaction_le_ratio {K : Kernel X} (hk : Positive K) {h : ℕ}
    (hz : 0 < partition μ K (2*h))
    (hu : 0 < opened μ K (2*h)) (hv : 0 < opened μ K h) :
    interaction μ K h ≤ ratio μ K h := by
  have ht : 0 < twice μ K h := by rw [square μ hk]; positivity
  have he := log_le_sub_one_of_pos (div_pos (mul_pos ht hz) (pow_pos hu 2))
  rw [log_div (mul_pos ht hz).ne' (pow_pos hu 2).ne',log_mul ht.ne' hz.ne',log_pow] at he
  push_cast at he
  unfold ratio interaction
  linarith

end Seam
