import SeamPair
import ThermalCycle
import ThermalWords

/-! A reciprocal kernel insertion cuts a single edge out of the cyclic
density. Two such insertions at opposite edges measure the interaction
between the cuts. -/
noncomputable section
namespace Seam
open Thermal MeasureTheory

variable {X : Type} [TopologicalSpace X]

def mark (K : Kernel X) {H : ℕ} [NeZero H] (i : Fin H) (u : Fin H → X) : ℂ :=
  (K (u i, u (i+1)))⁻¹

def firstCut (h : ℕ) [NeZero h] : Fin (2*h) :=
  ⟨h-1, by have := NeZero.ne h; omega⟩

def secondCut (h : ℕ) [NeZero h] : Fin (2*h) :=
  ⟨2*h-1, by have := NeZero.ne h; omega⟩

variable [MeasurableSpace X] (μ : Measure X)

def num (K : Kernel X) (H : ℕ) [NeZero H] (F : (Fin H → X) → ℂ) : ℝ :=
  (∫ u : Fin H → X, (∏ i : Fin H, K (u i, u (i+1))) * F u ∂Measure.pi (fun _ => μ)).re

def mean (K : Kernel X) (H : ℕ) [NeZero H] (F : (Fin H → X) → ℂ) : ℝ :=
  num μ K H F / partition μ K H

variable [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
  [IsProbabilityMeasure μ] {K : Kernel X}

theorem num_cuts (hne : ∀ z, K z ≠ 0) {H : ℕ} [NeZero H] (s : Finset (Fin H)) :
    num μ K H (∏ i ∈ s, mark K i) =
      loop μ id (List.ofFn (fun i : Fin H => if i ∈ s then (1 : Kernel X) else K)) := by
  unfold num
  rw [cycle_integral μ _ (H := H) (by simp)]
  apply congrArg Complex.re
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [Finset.prod_apply, ← Fintype.prod_ite_mem s (fun i => mark K i u),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [hi, mark, hne]

theorem num_mark (hne : ∀ z, K z ≠ 0) {H : ℕ} [NeZero H] (i : Fin H) :
    num μ K H (mark K i) = opened μ K H := by
  have hn := num_cuts μ hne {i}
  rw [Finset.prod_singleton] at hn
  rw [hn]
  let A := List.replicate i.val K ++ [(1 : Kernel X)]
  let B := List.replicate (H-1-i.val) K
  calc
    _ = loop μ id (A ++ B) := by
      congr 1
      apply List.ext_getElem
      · simp only [A, B, List.length_append, List.length_singleton, List.length_replicate,
          List.length_ofFn]
        omega
      intro j hj hj'
      simp only [A, B, List.getElem_ofFn, Finset.mem_singleton, Fin.ext_iff,
        List.getElem_append, List.getElem_replicate, List.getElem_singleton,
        List.length_append, List.length_singleton, List.length_replicate]
      split_ifs <;> first | rfl | omega
    _ = opened μ K H := by
      rw [loop_append_comm]
      unfold A B opened
      rw [← List.append_assoc, ← List.replicate_add, show H-1-i.val+i.val = H-1 by omega]

theorem num_pair (hne : ∀ z, K z ≠ 0) (h : ℕ) [NeZero h] :
    num μ K (2*h) (mark K (firstCut h) * mark K (secondCut h)) = twice μ K h := by
  have hh := NeZero.ne h
  have hd : firstCut h ≠ secondCut h := by
    simp only [firstCut, secondCut, ne_eq, Fin.ext_iff]
    omega
  have hn := num_cuts μ hne {firstCut h, secondCut h}
  rw [Finset.prod_pair hd] at hn
  rw [hn]
  unfold twice
  congr 1
  apply List.ext_getElem
  · simp only [List.length_append, List.length_singleton, List.length_replicate, List.length_ofFn]
    omega
  intro i hi hi'
  simp only [List.length_ofFn] at hi
  simp only [List.getElem_ofFn, Finset.mem_insert, Finset.mem_singleton, firstCut, secondCut,
    Fin.ext_iff, List.getElem_append, List.getElem_replicate, List.getElem_singleton,
    List.length_append, List.length_singleton, List.length_replicate]
  split_ifs <;> first | rfl | omega

theorem covariance (hne : ∀ z, K z ≠ 0) (h : ℕ) [NeZero h]
    (hz : 0 < partition μ K (2*h)) :
    twice μ K h * partition μ K (2*h) / (opened μ K (2*h))^2 - 1 =
      mean μ K (2*h) (mark K (firstCut h) * mark K (secondCut h)) /
        (mean μ K (2*h) (mark K (firstCut h)) *
          mean μ K (2*h) (mark K (secondCut h))) - 1 := by
  unfold mean
  rw [num_pair μ hne, num_mark μ hne, num_mark μ hne]
  rw [div_mul_div_comm, div_div_eq_mul_div, ← mul_assoc, div_mul_cancel₀ _ hz.ne', sq]

end Seam
