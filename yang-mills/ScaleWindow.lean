import ScaleUnits
import ScaleFloor

/-! A test at bounded physical size suffices, including noninteger
physical sides. Conversely successful tests cannot accumulate at zero
physical size on a realized Wilson trajectory. -/
noncomputable section
namespace Physical
open Filter MeasureTheory YangMills YangMills.Wilson Pressure WilsonStrip Real

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- A passing test on a box with side at most 2K physical units. -/
def PassAt (μ : Measure g.image) (β : ℝ) (d : ℕ+) (K : ℝ) : Prop :=
  ∃ t : ℕ, 2 ≤ t ∧ (t:ℝ) ≤ K * d.val ∧ drop μ β t ≤ 1/1000

/-- Comparison at arbitrarily fine meshes on each of arbitrarily
late prescribed volumes. The test size may vary with the cutoff. -/
def Tracks (C : WilsonFamily g) (K : ℝ) : Prop :=
  ∃ (h : GaugeGroup) (μ : Measure h.image), IsProbabilityMeasure μ ∧ μ.IsHaarMeasure ∧
    ∃ᶠ p : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      ∃ (β : ℝ) (d : ℕ+), PassAt μ β d K ∧
        Fits (boxes C N p) (Rect.logZ μ β d) ((C.period p).val / 2) ε

theorem direct {K : ℝ} (h : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    PassAt C.haar (C.beta N p) (C.denominator N) K) : Tracks C K := by
  refine ⟨g,C.haar,C.probability,C.invariantHaar,h.mono ?_⟩
  intro p hp ε he
  exact hp.mono fun N hN => ⟨C.beta N p,C.denominator N,hN,fits_self _ _ he⟩

theorem fixed_size {s : ℕ} (hs : 2 ≤ s) (h : Compared C s) : Tracks C s := by
  obtain ⟨h,μ,hp,hh,hf⟩ := h
  refine ⟨h,μ,hp,hh,hf.mono ?_⟩
  intro p hfp ε he
  refine (hfp ε he).mono ?_
  rintro N ⟨β,d,hb,hc⟩
  rw [scale_test μ β d hs] at hb
  exact ⟨β,d,⟨s*d.val,hs.trans (Nat.le_mul_of_pos_right _ d.property),
    (Nat.cast_mul _ _).le,hb⟩,hc⟩

theorem large_period (C : WilsonFamily g) (K : ℝ) :
    ∀ᶠ p in atTop, 2 ≤ (C.period p).val / 2 ∧ K ≤ (((C.period p).val / 2 : ℕ):ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt K
  filter_upwards [C.periodStrict.tendsto_atTop.eventually (eventually_ge_atTop (2*n+4))]
    with p hp
  exact ⟨by omega,hn.le.trans (Nat.cast_le.mpr (by omega))⟩

theorem tracks_rate {K : ℝ} (hk : 0 < K) (ev : ∀ p, Even (C.period p).val)
    (h : Tracks C K) :
    ∃ᶠ p in atTop, ∃ᶠ N in atTop, defect C N p < exp (-speed K * (C.period p).val) := by
  obtain ⟨_,μ,hμ,hh,h⟩ := h
  refine (h.and_eventually (large_period C K)).mono ?_
  intro p hp
  let H := (C.period p).val / 2
  have he : (C.period p).val = 2*H := (Nat.mul_div_cancel' (even_iff_two_dvd.mp (ev p))).symm
  have hH : 2 ≤ H := hp.2.1
  have hε : 0 < exp (-speed K * (2 * H)) / 16 := by positivity
  refine (hp.1 _ hε).mono ?_
  rintro N ⟨β,d,⟨t,ht,hle,hu⟩,hf⟩
  rw [box_ratio C N p he hH, he, Nat.cast_mul,Nat.cast_ofNat]
  apply exp_bound (exp_pos _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (speed_pos hk).le) (by positivity)))
  linarith [comparison hH hf,bounded_test μ β d hk hH hp.2.2 ht hle hu]

section
variable {G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (November.source G)}
    {run : Construction (November.source G)}

theorem scale_floor (hr : run.Realizes B) :
    ∃ a : ℝ, 0 < a ∧ ¬ Tracks run.family a := by
  obtain ⟨M,hM,hl⟩ := finite_rate hr
  let a := Real.log 2 / (4*M)
  have ha : 0 < a := speed_pos hM
  have he : speed a = M := by
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold speed a
    field_simp
  refine ⟨a,ha,fun ht => ?_⟩
  have h := tracks_rate ha (even_period hr) ht
  rw [he] at h
  obtain ⟨p,hp,hp'⟩ := (h.and_eventually hl).exists
  obtain ⟨N,hn,hn'⟩ := (hp.and_eventually hp').exists
  exact hn.not_ge hn'

theorem no_early_test (hr : run.Realizes B) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      ¬PassAt run.family.haar (run.family.beta N p) (run.family.denominator N) a := by
  obtain ⟨a,ha,h⟩ := scale_floor hr
  refine ⟨a,ha,?_⟩
  by_contra bad
  apply h
  apply direct
  intro hneg
  exact bad (hneg.mono fun _ hp => not_frequently.mp hp)

end

theorem target_of_window
    (input : ∀ g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      g.IsSimple → ∃ (B : Maxwell.Reference (November.source g))
        (run : Construction (November.source g)), run.Realizes B ∧
        ∃ K : ℝ, 0 < K ∧ Tracks run.family K) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_defect
  intro g hg
  obtain ⟨B,run,hr,K,hk,h⟩ := input g hg
  exact ⟨B,run,hr,_,speed_pos hk,tracks_rate hk (even_period hr) h⟩

end Physical
