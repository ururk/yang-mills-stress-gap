import Mathlib

/-! Detecting a value below a threshold from moments of a probability law. -/

open MeasureTheory Filter Set

namespace PhaseChoice

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {f : X → ℝ}

/-- A single shift above the range works for all sufficiently large powers.
The neighborhood of the witness can have arbitrarily small positive mass. -/
theorem eventually_above (hf : Continuous f) {a : ℝ} (h : ∃ x, f x < a) :
    ∃ B : ℝ, a < B ∧ (∀ y, f y ≤ B) ∧
      ∀ᶠ k : ℕ in atTop, (B - a)^k < ∫ x, (B - f x)^k ∂μ := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨t, hxt, hta⟩ := exists_between hx
  let U := {y | f y < t}
  have hu : IsOpen U := isOpen_lt hf continuous_const
  have hm : 0 < μ.real U :=
    ENNReal.toReal_pos (hu.measure_pos μ ⟨x, hxt⟩).ne' (measure_ne_top μ U)
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ _⟩ hf.continuousOn
  let B := max (a + 1) (f z)
  have ha : a < B := lt_of_lt_of_le (lt_add_one a) (le_max_left _ _)
  have hb (y : X) : f y ≤ B := (hz (mem_univ y)).trans (le_max_right _ _)
  refine ⟨B, ha, hb, ?_⟩
  have hp : 0 < B - a := sub_pos.mpr ha
  have hq : 1 < (B - t) / (B - a) := (one_lt_div hp).mpr (sub_lt_sub_left hta _)
  have ht : Tendsto (fun k : ℕ => μ.real U * ((B - t) / (B - a))^k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop hm
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with k hk
  have hi : Integrable (fun y => (B - f y)^k) μ :=
    ((continuous_const.sub hf).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change 1 < μ.real U * ((B - t) / (B - a))^k at hk
  rw [div_pow, ← mul_div_assoc, one_lt_div (pow_pos hp k)] at hk
  apply hk.trans_le
  rw [← smul_eq_mul, ← setIntegral_const]
  refine le_trans (setIntegral_mono_on integrableOn_const hi.integrableOn hu.measurableSet ?_)
    (setIntegral_le_integral hi (ae_of_all μ fun y => pow_nonneg (sub_nonneg.mpr (hb y)) k))
  intro y hy
  exact pow_le_pow_left₀ (sub_nonneg.mpr (hta.trans ha).le)
    (sub_le_sub_left (show f y < t from hy).le B) k

/-- Odd powers also give a converse for an arbitrary shift, including shifts
below the threshold. This makes the moment test independent of a bound on f. -/
theorem odd_minimum (hf : Continuous f) (a : ℝ) :
    (∃ x, f x < a) ↔
      ∃ (B : ℝ) (k : ℕ), Odd k ∧ (B - a)^k < ∫ x, (B - f x)^k ∂μ := by
  constructor
  · intro h
    obtain ⟨B, -, -, he⟩ := eventually_above μ hf h
    obtain ⟨n, hn⟩ := eventually_atTop.1 he
    exact ⟨B, 2*n + 1, odd_two_mul_add_one n, hn _ (by omega)⟩
  rintro ⟨B, k, hk, h⟩
  by_contra! hmin
  have hi : Integrable (fun y => (B - f y)^k) μ :=
    ((continuous_const.sub hf).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply h.not_ge
  calc
    _ ≤ ∫ _ : X, (B - a)^k ∂μ :=
      integral_mono hi (integrable_const _) fun x => hk.pow_le_pow.mpr (sub_le_sub_left (hmin x) B)
    _ = (B - a)^k := by simp

end PhaseChoice
