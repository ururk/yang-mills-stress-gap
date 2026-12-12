import OrbitPhysical
import OrbitLoops
import OrbitGlobal
import OrbitRate
import OrbitScale

/-! A low-action test on the original Wilson torus. Loss is bounded,
so the error from suppressing high action vanishes uniformly in volume. -/
noncomputable section
namespace Orbit
open MeasureTheory Filter Slice
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) (h : ℕ+) (i : Fin 4)

def low := expect μ β (fun U => cut (width β) U * observable μ β h i U)

variable [μ.IsHaarMeasure]

theorem low_fix {T : Finset (Edges h i)} (ht : Fixable T) :
    low μ β h i =
    (∫ U : Rect.Configuration g (shape h i),
      Real.exp (-β * Rect.wilsonEnergy (clip T U)) *
        (cut (width β) (clip T U) * observable μ β h i (clip T U)) ∂(prior μ h i)) /
    (∫ U : Rect.Configuration g (shape h i),
      Real.exp (-β * Rect.wilsonEnergy (clip T U)) ∂(prior μ h i)) := by
  unfold low expect
  rw [normalizer_fix μ β ht]
  refine congrArg (· / _) ?_
  apply fix_single μ ht (u:=1)
  · exact (continuous_const.mul (Rect.continuous_energy g (shape h i))).rexp.mul
      ((cut_cont g _ _).mul (obs_cont μ β h i))
  · intro σ U
    simp only [cut,energy,obs_act]

theorem low_nonneg : 0 ≤ low μ β h i := by
  refine div_nonneg (integral_nonneg fun U => ?_) (Rect.positive μ β _).le
  exact mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (le_max_left _ _) (obs_bounds μ β h i U).1)

theorem low_compare (hb : 0 < β) :
    1 - score μ β h i ≤ low μ β h i + density μ (shape h i) β / width β ∧
    (low μ β h i)^2 ≤ 2 * (1 - score μ β h i) := by
  have he := cut_estimate μ β (width_pos hb) (obs_cont μ β h i) (obs_bounds μ β h i)
  rw [← physical μ β h i] at he
  exact ⟨(risk_lower (state μ β h i)).trans (sub_le_iff_le_add.mp he.1),
    (pow_le_pow_left₀ (low_nonneg μ β h i) he.2 2).trans (risk_upper (state μ β h i))⟩

theorem low_pressure (hb : 0 < β) :
    (low μ β h i)^2 ≤ 2 * Physical.drop μ β (2*h.val) :=
  (low_compare μ β h i hb).2.trans
    (mul_le_mul_of_nonneg_left (score_le_drop μ β h i) (by norm_num))

theorem low_pass (hb : 0 < β)
    (hd : ∀ l : Rect.Size, density μ l β / width β < 1/120002)
    (hl : ∀ j, low μ β h j ≤ 1/120002) :
    Physical.drop μ β (2*h.val) ≤ 1/1000 := by
  apply affinity_test μ β h
  intro j
  apply (low_compare μ β h j hb).1.trans
  exact (add_le_add (hl j) (hd _).le).trans (by norm_num)

theorem discard {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, 0 < b ∧ ∀ l : Rect.Size, density μ l b / width b < ε :=
  small_discard μ (rate μ) he

end Orbit
