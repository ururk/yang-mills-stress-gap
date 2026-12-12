import Spectral

/-! A sparse exponential bound on a mixture of nonnegative, nonincreasing,
log-convex sequences controls every phase in the support. -/

open MeasureTheory Filter Set

namespace PhaseDecay

lemma propagate (D : ℕ → ℝ)
    (hl : ∀ n : ℕ, D (n + 1) ^ 2 ≤ D n * D (n + 2))
    {n : ℕ} {q c : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hd : c ≤ D n) (hr : q * D n ≤ D (n + 1)) (k : ℕ) :
    c * q ^ k ≤ D (n + k) ∧ q * D (n + k) ≤ D (n + k + 1) := by
  induction k with
  | zero => simpa using And.intro hd hr
  | succ k ih =>
    have h0 : 0 < D (n + k) := lt_of_lt_of_le (mul_pos hc (pow_pos hq k)) ih.1
    have h1 : 0 < D (n + k + 1) := lt_of_lt_of_le (mul_pos hq h0) ih.2
    rw [Nat.add_succ]
    constructor
    · rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ih.1 hq.le).trans ((mul_comm _ _).le.trans ih.2)
    · apply le_of_mul_le_mul_left _ h0
      calc
        _ = (q * D (n + k)) * D (n + k + 1) := by
          change D (n + k) * (q * D (n + k + 1)) = _
          rw [← mul_assoc, mul_comm (D (n + k)) q]
        _ ≤ D (n + k + 1) ^ 2 := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right ih.2 h1.le
        _ ≤ _ := hl (n + k)

/-- In particular, the conclusion holds even for individual characters of
measure zero. No uniform lower bound on the mass of neighborhoods is required. -/
theorem phase_decay {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (D : X → ℕ → ℝ)
    (hcont : ∀ n, Continuous (fun x => D x n))
    (hpos : ∀ x n, 0 ≤ D x n)
    (hdec : ∀ x n, D x (n + 1) ≤ D x n)
    (hlc : ∀ x n, D x (n + 1) ^ 2 ≤ D x n * D x (n + 2))
    {m C : ℝ}
    (h : ∃ᶠ j : ℕ in atTop, (∫ x, D x j ∂μ) ≤ C * Real.exp (-m * (j : ℝ))) :
    ∀ x n, D x (n + 1) ≤ Real.exp (-m) * D x n := by
  intro x n
  by_contra! hbad
  let r := Real.exp (-m)
  have hr : 0 < r := Real.exp_pos _
  have hd : 0 < D x n := lt_of_le_of_lt (mul_nonneg hr.le (hpos x n))
    (hbad.trans_le (hdec x n))
  obtain ⟨q, hqr, hq'⟩ := exists_between ((lt_div_iff₀ hd).mpr hbad)
  have hq : 0 < q := hr.trans hqr
  have hq1 : q ≤ 1 := hq'.le.trans ((div_le_one hd).mpr (hdec x n))
  let c := D x n / 2
  have hc : 0 < c := half_pos hd
  let U : Set X := {y | c < D y n} ∩ {y | q * D y n < D y (n+1)}
  have hu : IsOpen U := (isOpen_lt continuous_const (hcont n)).inter
    (isOpen_lt (continuous_const.mul (hcont n)) (hcont (n+1)))
  have hx : x ∈ U := ⟨half_lt_self hd, (lt_div_iff₀ hd).mp hq'⟩
  have hm : 0 < μ.real U := ENNReal.toReal_pos
    (hu.measure_pos μ ⟨x, hx⟩).ne' (measure_ne_top μ U)
  have ht : Tendsto (fun j : ℕ => (μ.real U * c) * (q / r) ^ j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr).mpr hqr)).const_mul_atTop (mul_pos hm hc)
  obtain ⟨j, hupper, hj, hlarge⟩ :=
    (h.and_eventually ((eventually_ge_atTop n).and (ht.eventually (eventually_gt_atTop C)))).exists
  have hj' : Integrable (fun y => D y j) μ :=
    (hcont j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlower : μ.real U * (c * q ^ j) ≤ ∫ y, D y j ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine le_trans (setIntegral_mono_on integrableOn_const hj'.integrableOn hu.measurableSet ?_)
      (setIntegral_le_integral hj' (ae_of_all μ fun y => hpos y j))
    intro y hy
    have hprop := (propagate (D y) (hlc y) hq hc hy.1.le hy.2.le (j - n)).1
    rw [Nat.add_sub_of_le hj] at hprop
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq1 (Nat.sub_le j n)) hc.le).trans hprop
  rw [mul_comm (-m), Real.exp_nat_mul] at hupper
  apply hlarge.not_ge
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos hr j)).mpr
  rw [mul_assoc (μ.real U)]
  exact hlower.trans hupper

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills Spectral

/-- A second difference removes the vacuum atom. On a closed energy interval
strictly between zero and m its multiplier stays bounded below, so exponential
decay with rate m along arbitrarily late integer times excludes the interval. -/
theorem band_null_of_frequent_second_diff (μ : Measure Spacetime) [IsFiniteMeasure μ]
    {m C : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, (∫ p in positive,
      Real.exp (-(n : ℝ) * time p) * (1 - Real.exp (-time p)) ^ 2 ∂μ) ≤
      C * Real.exp (-m * (n : ℝ))) :
    μ (band m) = 0 := by
  let a (k : ℕ) := 1 / ((k : ℝ) + 1)
  let S (k : ℕ) := {p : Spacetime | a k ≤ time p ∧ time p ≤ m - a k}
  have hcover : band m ⊆ ⋃ k, S k := by
    rintro p ⟨hp, hm⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hp (sub_pos.mpr hm))
    obtain ⟨h1, h2⟩ := lt_min_iff.mp hk
    exact mem_iUnion.mpr ⟨k, h1.le, by dsimp only [a]; linarith only [h2]⟩
  apply measure_mono_null hcover
  apply measure_iUnion_null
  intro k
  by_contra hne
  have ha : 0 < a k := by unfold a; positivity
  have hs : MeasurableSet (S k) :=
    (measurableSet_le measurable_const ct.measurable).inter
      (measurableSet_le ct.measurable measurable_const)
  have hsub : S k ⊆ positive := fun _ hp => ha.trans_le hp.1
  have hμ : 0 < μ.real (S k) := ENNReal.toReal_pos hne (measure_ne_top μ _)
  have hw : 0 < 1 - Real.exp (-a k) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hlim : Tendsto (fun n : ℕ =>
      (μ.real (S k) * (1 - Real.exp (-a k)) ^ 2) * Real.exp ((n : ℝ) * a k)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const ha)).const_mul_atTop (mul_pos hμ (pow_pos hw 2))
  obtain ⟨n, hu, hbig⟩ := (h.and_eventually (hlim.eventually (eventually_gt_atTop C))).exists
  let F (p : Spacetime) := Real.exp (-(n : ℝ) * time p) * (1 - Real.exp (-time p)) ^ 2
  have hF (p : Spacetime) : 0 ≤ F p := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hi : IntegrableOn F positive μ := by
    have hc : Continuous F := (continuous_const.mul ct).rexp.mul
      ((continuous_const.sub ct.neg.rexp).pow 2)
    apply (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := μ) positive_meas] with p hp
    rw [Real.norm_of_nonneg (hF p)]
    have hp' : 0 < time p := hp
    have h1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) n)) hp'.le)
    have h2 : 0 ≤ 1 - Real.exp (-time p) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp'.le))
    exact mul_le_one₀ h1 (sq_nonneg _) (pow_le_one₀ h2 (sub_le_self _ (Real.exp_pos _).le))
  have hl : μ.real (S k) *
      (Real.exp (-(n : ℝ) * (m - a k)) * (1 - Real.exp (-a k)) ^ 2) ≤
      ∫ p in positive, F p ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine le_trans (setIntegral_mono_on integrableOn_const (hi.mono_set hsub) hs ?_)
      (setIntegral_mono_set hi (Eventually.of_forall hF) (Eventually.of_forall fun _ hp => hsub hp))
    intro p hp
    refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp.2
      (neg_nonpos.mpr (Nat.cast_nonneg _)))) ?_ (sq_nonneg _) (Real.exp_pos _).le
    exact pow_le_pow_left₀ hw.le
      (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hp.1)) _) _
  apply hbig.not_ge
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-m * (n : ℝ)))
  refine le_trans (le_of_eq ?_) (hl.trans hu)
  rw [mul_assoc, ← Real.exp_add, show (n : ℝ) * a k + -m * (n : ℝ) =
    -(n : ℝ) * (m - a k) by ring]
  ring

theorem band_null_of_second_diff (μ : Measure Spacetime) [IsFiniteMeasure μ]
    {m C : ℝ}
    (h : ∀ n : ℕ, (∫ p in positive,
      Real.exp (-(n : ℝ) * time p) * (1 - Real.exp (-time p)) ^ 2 ∂μ) ≤
      C * Real.exp (-m * (n : ℝ))) :
    μ (band m) = 0 :=
  band_null_of_frequent_second_diff μ (Eventually.of_forall h).frequently

end PhaseDecay
