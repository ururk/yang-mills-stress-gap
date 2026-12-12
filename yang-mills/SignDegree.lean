import RatioSign
import RatioCost
import SignLoss

/-! When the degree grows slowly, the sign criterion forces a common gap.
The estimate is sensitive to the order of the limits and allows equality
at the threshold on the finite lattice. -/
noncomputable section
namespace PhaseChoice.Ratio
open YangMills YangMills.Wilson Filter MeasureTheory WilsonPair
open scoped Topology

section
variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

def Witness (C : WilsonFamily g) (o : ℕ → ℕ) (v : C.Token) (q : ℝ) (j k : ℕ) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ᶠ l : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    0 ≤ finiteShift C v q j k n (o l) N - 1

/-- At unbounded separations the degree may grow as fast as (s/q)^j,
where q < s < 1 are fixed in advance. -/
def Limited (C : WilsonFamily g) (o : ℕ → ℕ) (v : C.Token) : Prop :=
  ∃ (q : ℚ) (s : ℝ), 0 < (q:ℝ) ∧ (q:ℝ) < s ∧ s < 1 ∧
    ∃ᶠ j in atTop, ∃ k : ℕ, Odd k ∧ (k:ℝ) * (q:ℝ)^j ≤ s^j ∧ Witness C o v q j k

theorem limited_sparse (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    {v : C.Token} (hv : T.project v = density T) (h : Limited C o v) :
    ∃ m K : ℝ, 0 < m ∧ 0 ≤ K ∧ Sparse T m K := by
  obtain ⟨q,s,hq,hqs,hs,h⟩ := h
  have hs0 := hq.trans hqs
  have hr := hc.reconstruction
  let := hr.normalized
  obtain ⟨M,hM,hMq⟩ := rdiff_lower hr P hq (hqs.trans hs)
  obtain ⟨L,hL,hLs⟩ := rdiff_lower hr P hs0 hs
  have hsub := sub_pos.mpr hqs
  let A := (Real.exp 1 * M + L) / (s - q)
  have ha : 0 < A := by unfold A; positivity
  have hsmall : ∀ᶠ j : ℕ in atTop, M * s^j < 1 := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs).const_mul M
    rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds zero_lt_one)
  have hzero := Metric.tendstoUniformly_iff.mp (uniform_zero hr P) 1 zero_lt_one
  refine ⟨-Real.log s,A / s,neg_pos.mpr (Real.log_neg hs0 hs),(div_pos ha hs0).le,?_⟩
  refine (h.and_eventually (hsmall.and hzero)).mono ?_
  rintro j ⟨⟨k,hk,hks,hw⟩,hsm,hz⟩
  let f := fun i => rdiff T q i j
  have ht : 1 ≤ ∫ i, (1 - f i)^k ∂T.phaseMeasure := by
    apply ge_of_tendsto_of_frequently (finite_shift_limit hf ho hc P hv q j k)
    simp only [frequently_curry_iff]
    exact hw.mono fun n hn => hn.mono fun l hl => hl.mono fun N hN => sub_nonneg.mp hN
  have hi : Integrable f T.phaseMeasure :=
    (continuous_diff hr q j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : Integrable (fun i => (1 - f i)^k) T.phaseMeasure :=
    ((continuous_const.sub (continuous_diff hr q j)).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hkM : (k:ℝ) * (M * (q:ℝ)^j) ≤ M * s^j := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hks hM.le
  have hb (i : T.Character) : -(M * (q:ℝ)^j) ≤ f i ∧ f i ≤ 1 := by
    have hs' := (density_moments P).shape
    have h1 := hz i
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hs'.nonneg i j)] at h1
    exact ⟨by rw [← neg_mul]; exact hMq i j,
      (sub_le_self _ (mul_nonneg hq.le (hs'.nonneg i j))).trans
        ((hs'.decreasing i j).trans h1.le)⟩
  have hu := (sign_loss T.phaseMeasure hi hp hk (by positivity) (hkM.trans hsm.le) hb ht).trans
    (mul_le_mul_of_nonneg_left hkM (Real.exp_pos _).le)
  have hd : Integrable (fun i => D T (density T) i j) T.phaseMeasure :=
    (contD hr _ j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : (s - (q:ℝ)) * (∫ i, D T (density T) i j ∂T.phaseMeasure) ≤
      (∫ i, f i ∂T.phaseMeasure) + L * s^j := by
    rw [← integral_const_mul]
    have hcst : (∫ _ : T.Character, L * s^j ∂T.phaseMeasure) = L * s^j := by simp
    rw [← hcst, ← integral_add hi (integrable_const _)]
    refine integral_mono (hd.const_mul _) (hi.add (integrable_const _)) fun i => ?_
    have hh := hLs i j
    change (s - (q:ℝ)) * D T (density T) i j ≤ rdiff T q i j + L * s^j
    unfold rdiff at hh ⊢
    linarith only [hh]
  rw [← mixtureD hr,neg_neg,mul_add,mul_one,Real.exp_add,Real.exp_log hs0,
    mul_comm (Real.log s),Real.exp_nat_mul,Real.exp_log hs0]
  calc
    _ ≤ A * s^j := by
      unfold A
      rw [div_mul_eq_mul_div,le_div_iff₀ hsub,mul_comm _ (s - (q:ℝ))]
      linarith only [hm,hu]
    _ = A / s * (s^j * s) := by field_simp

theorem limited_common (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    {v : C.Token} (hv : T.project v = density T) (h : Limited C o v) :
    ∃ d : ℝ, 0 < d ∧ CommonGap P d :=
  (sparse_iff_common_gap hc.reconstruction P).mp (limited_sparse hf ho hc P hv h)

end

open November (source)
variable {g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (source g)} {C : WilsonFamily (source g)}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {o : ℕ → ℕ} {T : Hierarchy C}

/-- For a common positive lower gap, a single cluster suffices. -/
theorem common_single (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    {v : C.Token} (hv : T.project v = density T) {d : ℝ} (hd : 0 < d) (hg : CommonGap P d) :
    ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < 1 ∧ ∀ j, Witness C o v q j 1 := by
  let := hc.reconstruction.normalized
  obtain ⟨q,he,hq⟩ := exists_rat_btwn (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  refine ⟨q,(Real.exp_pos _).trans he,hq,fun j => ?_⟩
  have hf' := continuous_diff hc.reconstruction q j
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨T.selected,Set.mem_univ _⟩ hf'.continuousOn
  have hx' : rdiff T q x j < 0 :=
    sub_neg.mpr ((selected_ratios P (i := x) (d := d) (hg x) j).trans_lt
      (mul_lt_mul_of_pos_right he (positive ho hc P x j)))
  have hi : Integrable (fun i => (1 - rdiff T q i j)^1) T.phaseMeasure :=
    ((continuous_const.sub hf').pow 1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ha : 1 < ∫ i, (1 - rdiff T q i j)^1 ∂T.phaseMeasure := by
    apply lt_of_lt_of_le (b := ∫ _ : T.Character, 1 - rdiff T q x j ∂T.phaseMeasure)
    · simp only [integral_const,probReal_univ,one_smul]
      linarith only [hx']
    exact integral_mono (integrable_const _) hi fun i =>
      by simpa only [pow_one] using sub_le_sub_left (hx (Set.mem_univ i)) 1
  have hh := (finite_shift_limit hf ho hc P hv q j 1).eventually (lt_mem_nhds ha)
  simp only [eventually_curry_iff] at hh
  exact hh.frequently.mono fun n hn => hn.frequently.mono fun l hl =>
    hl.frequently.mono fun N hN => sub_nonneg.mpr (le_of_lt hN)

theorem limited_iff_common (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    {v : C.Token} (hv : T.project v = density T) :
    Limited C o v ↔ ∃ d : ℝ, 0 < d ∧ CommonGap P d := by
  refine ⟨limited_common hf ho hc P hv,?_⟩
  rintro ⟨d,hd,hg⟩
  obtain ⟨q,hq,h1,h⟩ := common_single hf ho hc P hv hd hg
  obtain ⟨s,hqs,hs⟩ := exists_between h1
  refine ⟨q,s,hq,hqs,hs,Eventually.frequently (Eventually.of_forall fun j =>
    ⟨1,odd_one,?_,h j⟩)⟩
  simpa using pow_le_pow_left₀ hq.le hqs.le j

end PhaseChoice.Ratio
