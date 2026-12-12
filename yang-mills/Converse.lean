import Lower
import FiniteCriterion

/-! The estimates in the draft reduction are also necessary.
This file proves the converse locally, separately from the draft. -/

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set Probe

noncomputable section
namespace Spectral
variable {H : HilbertSpace} {L : FieldLabels}

lemma laplace_upper (E : EnergyMomentumMeasure H) {d : ℝ}
    (hd : E.projection (band d) = 0) (v : H.carrier) (t : ℝ) (ht : 0 ≤ t) :
    weighted (E.diagonal v) 0 t ≤ ‖v‖ ^ 2 * Real.exp (-(d*t)) := by
  have hm := (proj_iff E v (band_meas d)).mp (DFunLike.congr_fun hd v)
  have h := weighted_upper _ d hm t ht
  have hu : (E.diagonal v).real positive ≤ ‖v‖ ^ 2 := by
    refine (measureReal_mono (subset_univ positive)).trans ?_
    rw [diagonal_norm E v MeasurableSet.univ, E.univ, ContinuousLinearMap.id_apply]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h.trans hu) (Real.exp_pos (-(d*t))).le)
  unfold weighted
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with p
  rw [← Real.exp_add]
  congr 1
  ring

lemma pos_witness (E : EnergyMomentumMeasure H) (v : H.carrier)
    (hv : E.projection positive v ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ 0 < (E.diagonal v).real (band a) := by
  by_contra! h
  apply hv
  apply (proj_iff _ _ positive_meas).mpr
  have hcover : positive ⊆ ⋃ n : ℕ, band ((n : ℝ) + 1) := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_gt (time p)
    exact mem_iUnion.mpr ⟨n, hp, by linarith⟩
  apply measure_mono_null hcover
  apply measure_iUnion_null
  intro n
  rw [← measureReal_eq_zero_iff]
  exact le_antisymm (h _ (by positivity)) measureReal_nonneg

theorem compare_of_gap (E : EnergyMomentumMeasure H) {d : ℝ}
    (hd : 0 < d) (hz : E.projection (band d) = 0)
    (f : ℕ → H.carrier) (hf : ∀ j, ‖f j‖ ≤ 1) :
    ∃ j : ℕ, ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∃ᶠ n : ℕ in atTop,
      weighted (E.diagonal (finitePacket f n)) 0 ((n : ℝ)^2) ≤
        K * weighted (E.diagonal (f j)) 0 (r * (n : ℝ)^2) := by
  by_cases h : ∃ j, E.projection positive (f j) ≠ 0
  · obtain ⟨j, hj⟩ := h
    obtain ⟨a, ha, hm⟩ := pos_witness E (f j) hj
    let B := (∑' i : ℕ, Real.exp (-(i : ℝ))) ^ 2
    let m := (E.diagonal (f j)).real (band a)
    have hK : 0 ≤ B/m := div_nonneg (sq_nonneg _) hm.le
    refine ⟨j, d/a, B/m, div_pos hd ha, hK, Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    let t := (n : ℝ)^2
    have hb : ‖finitePacket f n‖ ^ 2 ≤ B :=
      pow_le_pow_left₀ (norm_nonneg _) (packet_bound f hf n hn) _
    have hl := weighted_lower (E.diagonal (f j)) a 0 (d/a*t)
      (mul_nonneg (div_pos hd ha).le (sq_nonneg _))
    have he : d/a*t*(0-a) = -(d*t) := by field_simp; ring
    rw [he] at hl
    refine (laplace_upper E hz _ t (sq_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl hK)
    rw [← mul_assoc, div_mul_cancel₀ _ hm.ne']
  · push Not at h
    refine ⟨0, 1, 0, one_pos, le_rfl, Eventually.frequently ?_⟩
    filter_upwards with n
    have hp : E.projection positive (finitePacket f n) = 0 := by
      simp [finitePacket, map_sum, map_smul, h]
    have hh := (proj_iff _ _ positive_meas).mp hp
    simp [weighted, Measure.restrict_eq_zero.mpr hh]

theorem lower_step_iff :
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1.H2 ↔
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.H1 ∧
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.H2 := by
  constructor
  · intro h
    constructor
    · intro g C o T hn hg hC ho hT hf hs _ _ w
      obtain ⟨k, hk⟩ := h g C o T hn hg hC ho hT hf hs
      refine ⟨1 / ((k : ℝ)+1), ‖boundedWord T.theory w‖ ^ 2, by positivity, ?_⟩
      exact laplace_upper T.theory.energyMomentum (d := 1 / ((k : ℝ)+1)) hk (boundedWord T.theory w)
    · intro g C o T hn hg hC ho hT hf hs _ _ w
      obtain ⟨k, hk⟩ := h g C o T hn hg hC ho hT hf hs
      exact compare_of_gap T.theory.energyMomentum (d := 1 / ((k : ℝ)+1)) (by positivity) hk
        (fun i => boundedWord T.theory (w i)) (fun i => boundedWord_le T.theory (w i))
  · rintro ⟨h1, h2⟩
    exact OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.main h1 h2

end Spectral
