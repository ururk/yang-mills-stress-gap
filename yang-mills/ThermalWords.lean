import ThermalStrip

/-! The finite grid trace is cyclic. Passing to the limit lets us put
the first mark at the origin of each continuous transfer loop. -/

noncomputable section
namespace Thermal
open MeasureTheory Filter TopologicalSpace

variable {X : Type} [TopologicalSpace X]

@[simp] theorem empty_list (K : Kernel X) (H : ℕ) :
    emptyWord K H = List.ofFn (fun _ : Fin H => K) := by
  unfold emptyWord
  apply List.ext_getElem <;> simp

variable [MeasurableSpace X] [MetrizableSpace X] [CompactSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem loop_append_comm (a b : List (Kernel X)) :
    loop μ id (a ++ b) = loop μ id (b ++ a) := by
  by_cases h : a = [] ∧ b = []
  · simp [h.1,h.2]
  have hab : a ++ b ≠ [] := by simpa using h
  have hba : b ++ a ≠ [] := by simpa [and_comm] using h
  obtain ⟨G, hG⟩ := grids X
  have hl := loop_limit μ (fun k => (G k).approx)
    (fun k => (G k).approx_measurable) hG
  apply tendsto_nhds_unique (hl (a ++ b))
  apply (hl (b ++ a)).congr
  intro k
  rw [(G k).loop_eq μ _ hba, (G k).loop_eq μ _ hab]
  simp only [List.map_append, List.prod_append]
  rw [Matrix.trace_mul_comm]

variable (w F : Triple X)

theorem pair_rotate (H j : ℕ) (hj : 1 ≤ j) (hjH : j < H) :
    loop μ id (pairWord (strip μ w 1) (strip μ w F) H j) =
      loop μ id (List.ofFn fun i : Fin H =>
        strip μ w (if i.val = 0 ∨ i.val = j then F else 1)) := by
  unfold pairWord
  rw [List.append_assoc, List.append_assoc, loop_append_comm]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_append, List.length_replicate, List.length_singleton,
      List.length_ofFn]
    omega
  intro i hi hi'
  simp only [List.getElem_append, List.getElem_singleton, List.getElem_replicate,
    List.getElem_ofFn, List.length_append, List.length_singleton, List.length_replicate]
  split_ifs <;> first | rfl | omega

theorem four_rotate (H : ℕ) (hH : 4 ≤ H) :
    loop μ id (fourWord (strip μ w 1) (strip μ w F) H) =
      loop μ id (List.ofFn fun i : Fin H =>
        strip μ w (if i.val < 4 then F else 1)) := by
  rw [fourWord, loop_append_comm]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_append, List.length_replicate, List.length_ofFn]
    omega
  intro i hi hi'
  simp only [List.getElem_append, List.getElem_replicate, List.getElem_ofFn,
    List.length_replicate]
  split_ifs <;> rfl

end Thermal
