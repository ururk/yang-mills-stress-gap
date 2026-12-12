import BondCancel
import BondProbe
import BondPhysical

/-! An L¹ estimate for the remainder controls the full two-section
affinity. The subtracted function need not be a positive density. -/
noncomputable section
namespace Bond
open Slice MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) (h : ℕ+) (i : Fin 4)

def error {l : Rect.Size} (u : Twins g l → ℝ) :=
  (∫ z, |density β z - u z| ∂prior₂ g l μ) / (Rect.normalizer μ l β)^2

theorem pointwise {l : Rect.Size} {u : Twins g l → ℝ} {d : ℝ}
    (hu : ∀ z, |density β z - u z| ≤ d * density β z) :
    error μ β u ≤ d := by
  have hp := sq_pos_of_pos (Rect.positive μ β l)
  rw [error, div_le_iff₀ hp]
  calc
    _ ≤ ∫ z, d * density β z ∂prior₂ g l μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        ((compact_int (density_cont g l β)).const_mul _) (ae_of_all _ hu)
    _ = _ := by rw [integral_const_mul, density_integral]

variable [μ.IsHaarMeasure]

theorem comparison {u : Twins g (shape h i) → ℝ} (hc : Continuous u) (he : Cancels μ h u) :
    1 - score μ β h i ≤ error μ β u := by
  obtain ⟨f,hf,hl,hu,hh⟩ := probe μ β h i
  have h₁ := physical μ β h i hf hl
  have h₂ := residual μ (β:=β) hc he hf hl hu
  rw [error, le_div_iff₀ (sq_pos_of_pos (Rect.positive μ β _)), mul_comm]
  rw [← hh]
  exact h₁.symm.trans_le h₂

theorem pass (hu : ∀ j, ∃ u : Twins g (shape h j) → ℝ,
    Continuous u ∧ Cancels μ h u ∧ error μ β u ≤ 1/60001) :
    Physical.drop μ β (2*h.val) ≤ 1/1000 := by
  apply affinity_test μ β h
  intro j
  obtain ⟨u,hc,he,hd⟩ := hu j
  exact (comparison μ β h j hc he).trans hd

end Bond
