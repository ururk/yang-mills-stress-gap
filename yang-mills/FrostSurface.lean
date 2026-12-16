import FrostInfo
import FrostPressure

/-! Surface-order control of the finite-volume pressure excess with
a coefficient independent of the lattice spacing in the physical regime. -/
noncomputable section
namespace Frost
open Slice MeasureTheory Filter YangMills YangMills.Wilson
open scoped Classical WilsonCut

-- The four-axis sum from BalanceSurface, applied to the sharper information bound.
open Pressure Seam in
private theorem weighted (f : Pressure.Box → ℝ) (A : ℝ)
    (h : ∀ i : Fin 4, 2 * f (Seam.step 2 i) -
      f (Pressure.doubleAt (Seam.step 2 i) i) ≤ A * 2^i.val) :
    Pressure.test f 2 ≤ 32 * A := by
  have e₀ : step 2 0 = cube 2 := by funext j; fin_cases j <;> rfl
  have e₁ : doubleAt (step 2 0) 0 = step 2 1 := by funext j; fin_cases j <;> rfl
  have e₂ : doubleAt (step 2 1) 1 = step 2 2 := by funext j; fin_cases j <;> rfl
  have e₃ : doubleAt (step 2 2) 2 = step 2 3 := by funext j; fin_cases j <;> rfl
  have e₄ : doubleAt (step 2 3) 3 = cube (2*2) := by funext j; fin_cases j <;> rfl
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  rw [e₁, e₀] at h₀
  rw [e₂] at h₁
  rw [e₃] at h₂
  rw [e₄] at h₃
  norm_num at h₀ h₁ h₂ h₃
  unfold Pressure.test
  norm_num
  linarith only [h₀,h₁,h₂,h₃]


variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem surface : ∃ K : ℝ, 0 < K ∧ Surface μ K := by
  obtain ⟨A,ha,hi⟩ := information_uniform μ
  refine ⟨4*A,by positivity,?_⟩
  intro β hb h hl
  rw [← Physical.scale_test μ β h (by decide : 2 ≤ 2)]
  refine (weighted _ (2*A*((2*h.val : ℕ):ℝ)^3) ?_).trans (le_of_eq (by ring))
  intro j
  rw [identity μ β h j]
  exact (axis_info μ β h j).trans
    ((mul_le_mul_of_nonneg_left (hi β hb h j hl) (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_of_eq (by ring)))

theorem pressure_rate :
    ∃ A : ℝ, 0 < A ∧ ∀ β ≥ 1, ∀ t : ℕ, 2 ≤ t → Real.log β ≤ (t:ℝ) →
      0 ≤ Balance.pressure μ β t - Balance.bulk μ β ∧
      Balance.pressure μ β t - Balance.bulk μ β ≤ A/t := by
  obtain ⟨K,hk,hs⟩ := surface μ
  exact ⟨4*K,by positivity,fun _ hb t ht hl => pressure_bound μ hk.le hs hb t ht hl⟩

theorem physical_rate {B : Maxwell.Reference g} {C : WilsonFamily g} (W : WilsonData B C) :
    ∃ A : ℝ, 0 < A ∧ ∀ a : ℝ, 0 < a →
      ∀ᶠ N in atTop, ∀ p t : ℕ, 2 ≤ t → a * (C.denominator N).val ≤ (t:ℝ) →
        0 ≤ Balance.pressure C.haar (C.beta N p) t - Balance.bulk C.haar (C.beta N p) ∧
        Balance.pressure C.haar (C.beta N p) t - Balance.bulk C.haar (C.beta N p) ≤ A/t := by
  let _ := C.probability
  let _ := C.invariantHaar
  obtain ⟨K,hk,hs⟩ := surface C.haar
  exact ⟨4*K,by positivity,fun _ ha => pressure_running W hk.le hs ha⟩

end Frost
