import OrbitRunning
import OrbitRate

/-! Quantitative cost of an approximation using a finite number of cuts.
The density bound is independent of all side lengths. -/
noncomputable section
namespace Bond
open MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut

theorem power {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] {C : ℝ} (hc : 0 < C) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ β ≥ 1, ∀ l : Rect.Size,
      C * Orbit.density μ l β ≤ (A + B * Real.log β) / β := by
  obtain ⟨a,b,ha,hb,hr⟩ := Orbit.rate μ
  refine ⟨C*a,C*b,mul_pos hc ha,mul_nonneg hc.le hb,?_⟩
  intro β hβ l
  have hv : 0 < (Fintype.card (Rect.Site l) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Rect.Site l))
  have hm : β * Orbit.density μ l β ≤ a + b * Real.log β := by
    apply (Orbit.mean_le μ l β).trans
    rw [div_le_iff₀ hv]
    linarith only [hr β hβ l]
  rw [le_div_iff₀ (zero_lt_one.trans_le hβ)]
  linarith only [mul_le_mul_of_nonneg_left hm hc.le]

theorem optimize {e d : ℝ} {m : ℕ} (he : e ≤ 1/2) (hd : 0 ≤ d)
    (h : ∀ n : ℕ+, 1 - (m:ℝ) * ((n.val:ℝ)^2 * d + 1/(n.val:ℝ)) ≤ e) :
    1 ≤ 64 * (m:ℝ)^3 * d := by
  by_cases hz : m = 0
  · have h0 := h 1
    rw [hz,Nat.cast_zero,zero_mul,sub_zero] at h0
    exact (show 1 ≤ (0:ℝ) by linarith only [h0,he]).trans
      (mul_nonneg (by positivity) hd)
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hh := h ⟨4*m, Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hz)⟩
  change 1 - (m:ℝ) * (((4*m:ℕ):ℝ)^2 * d + 1/((4*m:ℕ):ℝ)) ≤ e at hh
  have hm' : (m:ℝ) * (1/(4*(m:ℝ))) = 1/4 := by field_simp
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_add, hm'] at hh
  linarith only [hh,he]

end Bond
