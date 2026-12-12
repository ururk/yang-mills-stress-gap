import ThermalQuadrature
import ThermalBasis

/-! Unmarked and marked cycles of a continuous transfer kernel. -/
noncomputable section
namespace Thermal
open MeasureTheory Filter
open scoped Topology ComplexOrder

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

def loop (r : X → X) (ls : List (Kernel X)) : ℝ :=
  match ls with
  | [] => 0
  | K::tail => (cycle μ r K tail).re

def emptyWord (K : Kernel X) (H : ℕ) := List.replicate H K
def pairWord (K M : Kernel X) (H j : ℕ) :=
  List.replicate (H-1-j) K ++ [M] ++ List.replicate (j-1) K ++ [M]
def fourWord (K M : Kernel X) (H : ℕ) :=
  List.replicate (H-4) K ++ List.replicate 4 M

theorem loop_limit [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (r : ℕ → X → X) (hm : ∀ k, Measurable (r k))
    (ht : ∀ x, Tendsto (fun k => r k x) atTop (𝓝 x)) (ls : List (Kernel X)) :
    Tendsto (fun k => loop μ (r k) ls) atTop (𝓝 (loop μ id ls)) := by
  cases ls with
  | nil => exact tendsto_const_nhds
  | cons K ls => exact (Complex.continuous_re.tendsto _).comp (cycle_limit μ r hm ht K ls)

namespace Grid
variable (G : Grid X)

def approx (G : Grid X) : X → X := fun x => G.site (G.cell x)

theorem loop_eq (ls : List (Kernel X)) (hne : ls ≠ []) :
    loop μ G.approx ls = (Matrix.trace (ls.map (G.transfer μ)).prod).re := by
  cases ls with
  | nil => contradiction
  | cons K ls => exact congrArg Complex.re (G.cycle_eq μ K ls)

theorem empty_eq (K : Kernel X) (H : ℕ) (h : 0 < H) :
    loop μ G.approx (emptyWord K H) = (Matrix.trace ((G.transfer μ K)^H)).re := by
  rw [G.loop_eq μ _ (by simp [emptyWord, h.ne'])]
  simp [emptyWord]

theorem pair_eq (K M : Kernel X) (H j : ℕ) :
    loop μ G.approx (pairWord K M H j) =
      (Matrix.trace ((G.transfer μ K)^(H-1-j) * G.transfer μ M *
        (G.transfer μ K)^(j-1) * G.transfer μ M)).re := by
  rw [G.loop_eq μ _ (by simp [pairWord])]
  simp [pairWord, Matrix.mul_assoc]

theorem four_eq (K M : Kernel X) (H : ℕ) :
    loop μ G.approx (fourWord K M H) =
      (Matrix.trace ((G.transfer μ K)^(H-4) * (G.transfer μ M)^4)).re := by
  rw [G.loop_eq μ _ (by simp [fourWord])]
  simp only [fourWord, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]

theorem comparison {K M : Kernel X} (hK : Positive K) (hM : Symmetric M)
    {H n : ℕ} (hn : 1 ≤ n) (h : 2*(n+2) ≤ H) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hz : 0 < loop μ G.approx (emptyWord K H))
    (hy : 0 < loop μ G.approx (emptyWord K (H*2)))
    (ht : loop μ G.approx (emptyWord K H) * loop μ G.approx (emptyWord K (H*3)) ≤
      (1+(q^H)^4)*(loop μ G.approx (emptyWord K (H*2)))^2) :
    curvature (fun j => loop μ G.approx (pairWord K M H j)) n ≤
      2 * q^(n-1) * loop μ G.approx (pairWord K M H 1) +
        q^H * (loop μ G.approx (fourWord K M H) + loop μ G.approx (emptyWord K H)) := by
  simp only [G.empty_eq μ K H (by omega), G.empty_eq μ K (H*2) (by omega),
    G.empty_eq μ K (H*3) (by omega), G.pair_eq μ, G.four_eq μ] at hz hy ht ⊢
  exact matrix_bound (G.pos μ hK) (G.herm μ hM) hn h hq hq' hz hy ht

end Grid
end Thermal
