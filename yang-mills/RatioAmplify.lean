import RatioFinite
import Reselect

/-! A fixed numerical threshold suffices for an odd moment. At each j the
degree is allowed to grow to compensate for a very small witness set. -/
noncomputable section
namespace PhaseChoice.Ratio
open YangMills YangMills.Wilson Filter MeasureTheory WilsonPair
open scoped Topology

theorem amplify {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] {f : X → ℝ} (hf : Continuous f) (hle : ∀ x, f x ≤ 1)
    (h : ∃ x, f x < 0) : ∃ k : ℕ, Odd k ∧ 2 < ∫ x, (1 - f x)^k ∂μ := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨t,hxt,ht⟩ := exists_between hx
  let U := {y | f y < t}
  have ho : IsOpen U := isOpen_lt hf continuous_const
  have hm : 0 < μ.real U :=
    ENNReal.toReal_pos (ho.measure_pos μ ⟨x, hxt⟩).ne' (measure_ne_top μ U)
  have hp : 1 < 1 - t := by linarith
  have htend := (tendsto_pow_atTop_atTop_of_one_lt hp).const_mul_atTop hm
  obtain ⟨n,hn⟩ := eventually_atTop.1 (htend.eventually (eventually_gt_atTop 2))
  let k := 2*n + 1
  refine ⟨k,odd_two_mul_add_one n,lt_of_lt_of_le (hn k (by unfold k; omega)) ?_⟩
  have hi : Integrable (fun y => (1 - f y)^k) μ :=
    ((continuous_const.sub hf).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change μ.real U * (1 - t)^k ≤ _
  rw [← smul_eq_mul, ← setIntegral_const]
  refine le_trans (setIntegral_mono_on integrableOn_const hi.integrableOn ho.measurableSet ?_)
    (setIntegral_le_integral hi (ae_of_all μ fun y => pow_nonneg (sub_nonneg.mpr (hle y)) k))
  intro y hy
  exact pow_le_pow_left₀ (zero_le_one.trans hp.le)
    (sub_le_sub_left (show f y < t from hy).le 1) k

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

theorem uniform_zero (hr : T.Reconstructed) (P : Reconstruction.Phases T) :
    TendstoUniformly (fun j i => D T (density T) i j) (fun _ => 0) atTop := by
  have h := density_moments P
  refine Antitone.tendstoUniformly_of_forall_tendsto (contD hr _) ?_ continuous_const ?_
  · intro m n hmn i
    exact antitone_nat_of_succ_le (h.shape.decreasing i) hmn
  intro i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.phase_summable i).tendsto_atTop_zero (h.shape.nonneg i) ?_
  intro n
  exact le_mul_of_one_le_left (h.shape.nonneg i n) (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem pass_iff (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {q : ℝ} (hq : 0 ≤ q) : ∀ᶠ j in atTop, Pass C o v q j ↔ ∃ i, rdiff T q i j < 0 := by
  let := hc.reconstruction.normalized
  let := hc.reconstruction.fullSupport
  obtain ⟨P⟩ := hc.vacuumSectors
  have hs := (density_moments P).shape
  filter_upwards [Metric.tendstoUniformly_iff.mp (uniform_zero hc.reconstruction P)
    1 zero_lt_one] with j hj
  refine ⟨pass_ratio hf ho hc hv,fun h => ?_⟩
  have hle (i : T.Character) : rdiff T q i j ≤ 1 := by
    have hb := hj i
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hs.nonneg i j)] at hb
    exact (sub_le_self _ (mul_nonneg hq (hs.nonneg i j))).trans
      ((hs.decreasing i j).trans hb.le)
  obtain ⟨k,hk,hk'⟩ := amplify T.phaseMeasure (continuous_diff hc.reconstruction q j) hle h
  refine ⟨k,hk,?_⟩
  have hh := (finite_shift_limit hf ho hc P hv q j k).eventually (lt_mem_nhds hk')
  simp only [eventually_curry_iff] at hh
  exact hh.frequently.mono fun n hn => hn.frequently.mono fun l hl =>
    hl.frequently.mono fun N hN => le_of_lt hN

end PhaseChoice.Ratio
