import WordProbe
import FinitePacket
import Quadratic

/-!
Use only finite superpositions of normalized field words. A coefficient first
seen in a low-energy band at index j has size on the scale exp(-nj).
At time n² it cannot be cancelled to precision exp(-b n²) by later terms.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set Probe
open scoped InnerProductSpace

noncomputable section
namespace Spectral

variable {H : HilbertSpace} {L : FieldLabels}

lemma diagonal_norm (E : EnergyMomentumMeasure H) (v : H.carrier)
    {s : Set Spacetime} (hs : MeasurableSet s) :
    (E.diagonal v).real s = ‖E.projection s v‖ ^ 2 := by
  have hi := ContinuousLinearMap.adjoint_inner_left (E.projection s) (E.projection s v) v
  have hi' := DFunLike.congr_fun (E.intersection hs hs) v
  rw [inter_self, ContinuousLinearMap.comp_apply] at hi'
  rw [E.selfAdjoint hs, hi', ← E.diagonalIdentity hs, inner_self_eq_norm_sq_to_K] at hi
  exact Complex.ofReal_injective (hi.symm.trans (Complex.ofReal_pow _ _).symm)

lemma packet_bound (f : ℕ → H.carrier) (hf : ∀ j, ‖f j‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖finitePacket f n‖ ≤ ∑' j : ℕ, Real.exp (-(j : ℝ)) := by
  unfold finitePacket
  refine le_trans (norm_sum_le _ _)
    (le_trans (Finset.sum_le_sum ?_) (Real.summable_exp_neg_nat.sum_le_tsum
      (Finset.range n) (fun i _ => (Real.exp_pos _).le)))
  intro j _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine le_trans (mul_le_of_le_one_right (Real.exp_pos _).le (hf j)) (Real.exp_le_exp.mpr ?_)
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (j : ℝ) by positivity)]

def finiteDecay (E : EnergyMomentumMeasure H) (f : ℕ → H.carrier) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, ∃ᶠ n : ℕ in atTop,
    weighted (E.diagonal (finitePacket f n)) b ((n : ℝ)^2) ≤ M

lemma decay_of_silent_band (E : EnergyMomentumMeasure H) {b : ℝ} (hb : 0 < b)
    (hz : E.projection (band b) = 0)
    (f : ℕ → H.carrier) (hf : ∀ j, ‖f j‖ ≤ 1) : finiteDecay E f := by
  refine ⟨b, hb, (∑' j : ℕ, Real.exp (-(j : ℝ))) ^ 2, Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  let v := finitePacket f n
  have h0 := (proj_iff E v (band_meas b)).mp (DFunLike.congr_fun hz v)
  refine (weighted_upper _ _ h0 _ (sq_nonneg _)).trans ?_
  refine (measureReal_mono (subset_univ positive)).trans ?_
  rw [diagonal_norm E v MeasurableSet.univ, E.univ, ContinuousLinearMap.id_apply]
  exact pow_le_pow_left₀ (norm_nonneg v) (packet_bound f hf n hn) 2

lemma finite_forces_band (E : EnergyMomentumMeasure H) (f : ℕ → H.carrier)
    (hf : ∀ j, ‖f j‖ ≤ 1) {b M : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, weighted (E.diagonal (finitePacket f n)) b ((n : ℝ)^2) ≤ M)
    {a : ℝ} (ha : a < b) : ∀ j, E.projection (band a) (f j) = 0 := by
  intro j
  by_contra hj
  obtain ⟨k, c, hc, hlow⟩ := eventual_lower f hf (E.projection (band a)) ⟨j, hj⟩
  have ht := quadratic_dominates (b-a) c (sub_pos.mpr ha) hc k
  obtain ⟨n, hn, hl, hgt⟩ :=
    (h.and_eventually (hlow.and (ht.eventually (eventually_gt_atTop M)))).exists
  apply hgt.not_ge
  refine le_trans ?_ ((weighted_lower _ a b _ (sq_nonneg _)).trans hn)
  rw [diagonal_norm E _ (band_meas a)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 2) (Real.exp_pos _).le

/-- Take any sequence of field words. No shared exponent or shared subsequence
is required. The tests involve only finitely many words at each integer n. -/
theorem low_gap_iff_finite (T : WightmanTheory H L) (h : T.W1) :
    (∃ b : ℝ, 0 < b ∧ T.energyMomentum.projection (band b) = 0) ↔
      ∀ w : ℕ → Word L, finiteDecay T.energyMomentum (fun j => boundedWord T (w j)) := by
  constructor
  · rintro ⟨b, hb, hz⟩ w
    exact decay_of_silent_band _ hb hz _ (fun j => boundedWord_le T (w j))
  · intro htest
    by_contra! hno
    have hall (n : ℕ) := word_witness T h _
      (hno (1 / ((n : ℝ) + 1)) (by positivity))
    choose w hw using hall
    obtain ⟨b, hb, M, hM⟩ := htest w
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hb
    exact hw n (finite_forces_band T.energyMomentum (fun j => boundedWord T (w j))
      (fun j => boundedWord_le T (w j)) hM hn n)

def finiteTest (T : WightmanTheory H L) : Prop :=
  (∃ w : Word L, T.energyMomentum.diagonal (boundedWord T w) positive ≠ 0) ∧
  ∀ w : ℕ → Word L, finiteDecay T.energyMomentum (fun j => boundedWord T (w j))

theorem gap_iff_finite (T : WightmanTheory H L) (h : T.W1) :
    PositiveFiniteMassGap T ↔ finiteTest T := by
  constructor
  · rintro ⟨b, c, hb, hc, hz, hn⟩
    have hp := (finite_cutoff T.energyMomentum).mp ⟨c, hc, hn⟩
    obtain ⟨w, hw⟩ := word_witness T h _ hp
    exact ⟨⟨w, mt (proj_iff _ _ positive_meas).mpr hw⟩, (low_gap_iff_finite T h).mp ⟨b, hb, hz⟩⟩
  · rintro ⟨⟨w, hw⟩, hd⟩
    have hp : T.energyMomentum.projection positive ≠ 0 :=
      fun hz => hw ((proj_iff _ _ positive_meas).mp (DFunLike.congr_fun hz _))
    obtain ⟨c, hc, hn⟩ := (finite_cutoff T.energyMomentum).mpr hp
    obtain ⟨b, hb, hz⟩ := (low_gap_iff_finite T h).mpr hd
    exact ⟨b, c, hb, hc, hz, hn⟩

theorem target_iff_finite :
    (type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main) ↔
      ∀ g : GaugeGroup, g.IsSimple →
        ∃ C : WilsonFamily g, WilsonRegularity C ∧
        ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
          HasTranslationStressTensor T ∧ finiteTest T.theory := by
  constructor
  · intro h g hg
    obtain ⟨C, hc, o, ho, T, ht, hf, hs, hm⟩ := h g hg
    exact ⟨C, hc, o, ho, T, ht, hf, hs, (gap_iff_finite T.theory ht.reconstruction.wightman.w1).mp hm⟩
  · intro h g hg
    obtain ⟨C, hc, o, ho, T, ht, hf, hs, hm⟩ := h g hg
    exact ⟨C, hc, o, ho, T, ht, hf, hs, (gap_iff_finite T.theory ht.reconstruction.wightman.w1).mpr hm⟩

end Spectral
