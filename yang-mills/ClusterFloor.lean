import ClusterWave
import ClusterLeak
import ClusterEnd

/-! Balanced, agreeing labels at the final length bound the adjusted
doubling gap below on the entire range of shorter boxes. -/
noncomputable section
namespace Cluster
open MeasureTheory Pressure
open YangMills (GaugeGroup)
open scoped WilsonCut

def Readable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (v : X → X → ℝ) (k : ℕ+) (ε : ℝ) : Prop :=
  ∃ L : Labels X k,
    (k.val:ℝ) * ((∑ i, (mass μ v L i)^2) + 4 * failure μ v L) ≤ 1+ε

theorem Readable.lower {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {v : X → X → ℝ} {k : ℕ+} {ε : ℝ}
    (h : Readable μ v k ε) (hv : Slice.State μ v) :
    -ε ≤ -Real.log (Slice.purity μ v) - Real.log (k.val:ℝ) := by
  obtain ⟨L,hL⟩ := h
  have hk : 0 < (k.val:ℝ) := Nat.cast_pos.mpr k.property
  have hp : 0 < Slice.purity μ v :=
    (pow_pos (Slice.affinity_pos hv) 4).trans_le (Slice.sandwich hv).2.2.1
  have hu := (mul_le_mul_of_nonneg_left (purity_labels hv L) hk.le).trans hL
  have he := Real.log_le_sub_one_of_pos (mul_pos hk hp)
  rw [Real.log_mul hk.ne' hp.ne'] at he
  linarith only [hu,he]

theorem read_floor {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] (β : ℝ) (d b k : ℕ+) {ε : ℝ}
    (h : ∀ x : Box, cube 2 ≤ x → x ≤ cube (2*b.val) → ∀ i : Fin 4, x i = 2*b.val →
      Readable (Rect.prior g (Rect.oriented d x i) μ) (amplitude μ β d b x i) k ε) :
    Floor (Rect.logZ μ β d) k b.val ε := by
  apply at_end μ β d k
  intro x hx hu i hi
  rw [gap_eq μ β d b x i k hx hi]
  exact (h x hx hu i hi).lower (state μ β d b x i hx hi)

end Cluster
