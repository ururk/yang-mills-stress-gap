import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-!
A sparse decay test for the exact spectral clause of the LTS Yang–Mills statement.
All spectral data come from the theory being tested. No field-theoretic assumption
is needed here. The field-word version in WordProbe uses W1.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology InnerProductSpace

noncomputable section
namespace Spectral
variable {H : HilbertSpace} {L : FieldLabels}

def positive : Set Spacetime := {p | 0 < time p}
def band (b : ℝ) : Set Spacetime := {p | 0 < time p ∧ time p < b}

lemma ct : Continuous time := PiLp.continuous_apply 2 _ timeAxis

lemma positive_meas : MeasurableSet positive :=
  measurableSet_lt measurable_const ct.measurable

lemma band_meas (b : ℝ) : MeasurableSet (band b) :=
  positive_meas.inter (measurableSet_lt ct.measurable measurable_const)

lemma proj_iff (E : EnergyMomentumMeasure H) (v : H.carrier)
    {s : Set Spacetime} (hs : MeasurableSet s) :
    E.projection s v = 0 ↔ E.diagonal v s = 0 := by
  have hi := ContinuousLinearMap.adjoint_inner_left (E.projection s) (E.projection s v) v
  have hi' := DFunLike.congr_fun (E.intersection hs hs) v
  rw [inter_self, ContinuousLinearMap.comp_apply] at hi'
  rw [E.selfAdjoint hs, hi', ← E.diagonalIdentity hs] at hi
  rw [← inner_self_eq_zero (𝕜 := ℂ), hi, Complex.ofReal_eq_zero, measureReal_eq_zero_iff]

lemma finite_cutoff (E : EnergyMomentumMeasure H) :
    (∃ c : ℝ, 0 < c ∧ E.projection (band c) ≠ 0) ↔ E.projection positive ≠ 0 := by
  constructor
  · rintro ⟨c, _, hc⟩ hz
    apply hc
    ext v
    apply (proj_iff E v (band_meas c)).mpr
    exact measure_mono_null (fun _ hp => hp.1)
      ((proj_iff E v positive_meas).mp (by rw [hz]; rfl))
  · intro he
    by_contra! h
    apply he
    ext v
    apply (proj_iff E v positive_meas).mpr
    have cover : positive ⊆ ⋃ n : ℕ, band ((n : ℝ) + 1) := by
      intro p hp
      obtain ⟨n, hn⟩ := exists_nat_gt (time p)
      exact mem_iUnion.mpr ⟨n, hp, by linarith⟩
    apply measure_mono_null cover
    apply measure_iUnion_null
    intro n
    exact (proj_iff E v (band_meas _)).mp (by rw [h _ (by positivity)]; rfl)

/-- A positive-energy Laplace transform multiplied by exp(t b). -/
def weighted (μ : Measure Spacetime) (b t : ℝ) : ℝ :=
  ∫ p in positive, Real.exp (t * (b - time p)) ∂μ

/-- Neither rate, prefactor nor unbounded sample set is fixed in advance. -/
def sparseDecay (μ : Measure Spacetime) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, ∃ᶠ t : ℝ in atTop, weighted μ b t ≤ M

lemma weight_integrable (μ : Measure Spacetime) [IsFiniteMeasure μ] (b t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun p => Real.exp (t * (b - time p))) positive μ := by
  have hc : Continuous (fun p => Real.exp (t * (b - time p))) :=
    (continuous_const.mul (continuous_const.sub ct)).rexp
  apply (integrable_const (Real.exp (t * b))).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := μ) positive_meas] with p hp
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ (le_of_lt hp)) ht)

lemma weighted_lower (μ : Measure Spacetime) [IsFiniteMeasure μ] (a b t : ℝ) (ht : 0 ≤ t) :
    μ.real (band a) * Real.exp (t * (b - a)) ≤ weighted μ b t := by
  have hsub : band a ⊆ positive := fun _ hp => hp.1
  have hi := weight_integrable μ b t ht
  rw [← smul_eq_mul, ← setIntegral_const]
  refine le_trans (setIntegral_mono_on (integrableOn_const) (hi.mono_set hsub) (band_meas a) ?_)
    (setIntegral_mono_set hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hp => hsub hp))
  intro p hp
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hp.2.le b) ht)

lemma weighted_upper (μ : Measure Spacetime) [IsFiniteMeasure μ] (b : ℝ)
    (hz : μ (band b) = 0) (t : ℝ) (ht : 0 ≤ t) :
    weighted μ b t ≤ μ.real positive := by
  have ha : ∀ᵐ p ∂μ, p ∉ band b := ae_iff.mpr (by simpa using hz)
  have hk : ∀ᵐ p ∂μ.restrict positive, Real.exp (t * (b - time p)) ≤ 1 := by
    filter_upwards [ae_restrict_mem positive_meas, ae_restrict_of_ae ha] with p hp h
    have hb : b ≤ time p := le_of_not_gt fun hlt => h ⟨hp, hlt⟩
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hb))
  unfold weighted
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    (integral_mono_ae (weight_integrable μ b t ht) (integrable_const (1 : ℝ)) hk)

/-- Sparse boundedness at a rate b excludes every smaller positive band. -/
theorem band_null (μ : Measure Spacetime) [IsFiniteMeasure μ] {b M : ℝ}
    (h : ∃ᶠ t : ℝ in atTop, weighted μ b t ≤ M) {a : ℝ} (hab : a < b) :
    μ (band a) = 0 := by
  by_contra hn
  have hm : 0 < μ.real (band a) :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm (mt (measureReal_eq_zero_iff (measure_ne_top μ (band a))).mp hn))
  have hl : Tendsto (fun t : ℝ => μ.real (band a) * Real.exp (t * (b - a))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hab))).const_mul_atTop hm
  obtain ⟨t, hM, ht, hlt⟩ :=
    (h.and_eventually ((eventually_ge_atTop 0).and (hl.eventually (eventually_gt_atTop M)))).exists
  exact hlt.not_ge ((weighted_lower μ a b t ht).trans hM)

end Spectral
