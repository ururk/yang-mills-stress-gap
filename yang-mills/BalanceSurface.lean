import BalanceSection
import BalancePack
import OrbitRate

/-! A surface-order bound from the entropy of disjoint opposite pairs.
The joint density, its marginals and the energy are at the same coupling. -/
noncomputable section
namespace Balance
open MeasureTheory Slice
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) (h : ℕ+) (i : Fin 4)

theorem budget :
    ((2*h.val : ℕ):ℝ) * (information μ β h i + 2 * single μ β h i) +
        β * Orbit.expect μ β (fun U : Rect.Configuration g (shape h i) => Rect.wilsonEnergy U) ≤
      -Real.log (Rect.normalizer μ (shape h i) β) := by
  have hv := state μ β h i
  have hn := pack μ h i (A := fun x y => amplitude μ β h i x y ^ 2)
    (joint_cont hv) (local_eq μ β h i) (joint_norm hv)
  have he := packed_trial μ β (likelihood_cont μ β h i)
    (fun U => pow_pos (hv.pos _ _) 2)
    (fun j : Fin (2*h.val) => Mirror.offset (shape h i) (j.val + 2)) hn
  rw [log_mean] at he
  exact he

theorem info_bound (hb : 0 ≤ β) {A : ℝ}
    (hl : -A * Fintype.card (Rect.Site (shape h i)) ≤
      Real.log (Rect.normalizer μ (shape h i) β)) :
    information μ β h i ≤ 16 * A * 2^i.val * ((2*h.val : ℕ):ℝ)^3 := by
  have hn : 0 < ((2*h.val : ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by decide) h.property)
  have hs : 0 ≤ single μ β h i := marginal_nonneg (state μ β h i)
  have hm := mul_nonneg hb (average_nonneg μ β (shape h i))
  rw [sites, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ofNat] at hl
  apply le_of_mul_le_mul_left _ hn
  linarith only [budget μ β h i, hm, mul_nonneg hn.le hs, hl]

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
  unfold test
  norm_num
  linarith only [h₀,h₁,h₂,h₃]

theorem surface (hb : 0 ≤ β) {A : ℝ} (hl : ∀ l : Rect.Size,
    -A * Fintype.card (Rect.Site l) ≤ Real.log (Rect.normalizer μ l β)) :
    Physical.drop μ β (2*h.val) ≤ 16 * (64*A) * ((2*h.val : ℕ):ℝ)^3 := by
  rw [← Physical.scale_test μ β h (by decide : 2 ≤ 2)]
  refine (weighted _ (32*A*((2*h.val : ℕ):ℝ)^3) ?_).trans (le_of_eq (by ring))
  intro j
  rw [identity μ β h j]
  exact (axis_info μ β h j).trans
    ((mul_le_mul_of_nonneg_left (info_bound μ β h j hb (hl _)) (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_of_eq (by ring)))

end Balance
