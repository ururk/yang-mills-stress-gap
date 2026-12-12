import RatioTarget

/-! A sign test suffices, without an error margin that survives the limits.
Only a single rational coefficient has to be kept fixed across all scales. -/
noncomputable section
namespace PhaseChoice.Ratio
open YangMills YangMills.Wilson Filter MeasureTheory WilsonPair
open scoped Topology
section
variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

/-- The value one is the reference value at zero difference. We allow the
test to approach one from above without any fixed positive margin. -/
def Sign (C : WilsonFamily g) (o : ℕ → ℕ) (v : C.Token) (q : ℝ) (j : ℕ) : Prop :=
  ∃ k : ℕ, Odd k ∧ ∃ᶠ n : ℕ in atTop, ∃ᶠ l : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    0 ≤ finiteShift C v q j k n (o l) N - 1

def Signs (C : WilsonFamily g) (o : ℕ → ℕ) (v : C.Token) : Prop :=
  ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < 1 ∧ ∃ᶠ j in atTop, Sign C o v q j

theorem signs_of_criterion {v : C.Token} (h : Criterion C o v) : Signs C o v := by
  obtain ⟨q,h0,h1,h⟩ := h
  refine ⟨q,h0,h1,h.mono fun j hj => ?_⟩
  obtain ⟨k,hk,ht⟩ := hj
  exact ⟨k,hk,ht.mono fun n hn => hn.mono fun l hl => hl.mono fun N hN =>
    sub_nonneg.mpr (le_trans (by norm_num : (1:ℝ) ≤ 2) hN)⟩

theorem sign_ratio (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {q : ℝ} {j : ℕ} (ht : Sign C o v q j) : ∃ i, rdiff T q i j ≤ 0 := by
  let := hc.reconstruction.normalized
  let := hc.reconstruction.fullSupport
  obtain ⟨P⟩ := hc.vacuumSectors
  obtain ⟨k,hk,h⟩ := ht
  have hz : 1 ≤ ∫ i, (1 - rdiff T q i j)^k ∂T.phaseMeasure := by
    apply ge_of_tendsto_of_frequently (finite_shift_limit hf ho hc P hv q j k)
    simp only [frequently_curry_iff]
    exact h.mono fun n hn => hn.mono fun l hl => hl.mono fun N hN => sub_nonneg.mp hN
  have hcont := continuous_diff hc.reconstruction q j
  obtain ⟨i,_,hi⟩ := isCompact_univ.exists_isMinOn
    ⟨T.selected,Set.mem_univ _⟩ hcont.continuousOn
  refine ⟨i,le_of_not_gt fun hpos => ?_⟩
  have hlt : (1 - rdiff T q i j)^k < 1 := by
    simpa using hk.strictMono_pow (sub_lt_self (1:ℝ) hpos)
  obtain ⟨x,hx⟩ := (odd_minimum T.phaseMeasure hcont (rdiff T q i j)).mpr
    ⟨1,k,hk,hlt.trans_le hz⟩
  exact hx.not_ge (hi (Set.mem_univ _))

theorem sign_envelope (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {q : ℝ} (hq : 0 < q) (ht : ∃ᶠ j in atTop, Sign C o v q j) :
    Envelope T (-Real.log q) 0 := by
  apply ht.mono
  intro j hj
  obtain ⟨i,hi⟩ := sign_ratio hf ho hc hv hj
  refine ⟨i,.inr ?_⟩
  rw [neg_neg,Real.exp_log hq]
  exact sub_nonpos.mp hi

def SignTest (run : Construction g) : Prop :=
  ∃ (p : ℕ → ℕ) (hi : StrictMono p) (v : run.family.Token),
    (run.refine p hi).hierarchy.project v = density (run.refine p hi).hierarchy ∧
    Signs run.family (p ∘ (run.refine p hi).indices) v

theorem sign_test_envelope {run : Construction g} (hr : run.Realizes B)
    (ht : SignTest run) : SomeEnvelope run := by
  obtain ⟨_,_,_,hf,hc⟩ := hr
  obtain ⟨p,hi,v,hv,q,hq,h1,h⟩ := ht
  exact ⟨p,hi,_,_,neg_pos.mpr (Real.log_neg hq h1),
    sign_envelope hf (hi.comp (run.refine p hi).increasing) (hc p hi) hv hq h⟩
end

open November (source)
theorem signs_iff_gap {g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (source g)} {C : WilsonFamily (source g)}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {o : ℕ → ℕ} {T : Hierarchy C}
    (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    {v : C.Token} (hv : T.project v = density T) :
    Signs C o v ↔ ∃ i d, 0 < d ∧ Gap P i d := by
  constructor
  · rintro ⟨q,hq,h1,h⟩
    exact (envelope_iff_gap hc.reconstruction P).mp
      ⟨_,_,neg_pos.mpr (Real.log_neg hq h1),sign_envelope hf ho hc hv hq h⟩
  exact fun h => signs_of_criterion ((criterion_iff_gap hf ho hc P hv).mpr h)

theorem target_of_one_sign_test
    (input : ∀ g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      g.IsSimple → ∃ (B : Maxwell.Reference (source g)) (run : Construction (source g)),
        run.Realizes B ∧ SignTest run) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_envelope
  intro g hg
  obtain ⟨B,run,hr,ht⟩ := input g hg
  exact ⟨B,run,hr,sign_test_envelope hr ht⟩

theorem target_of_sign_test (pub : November.Published)
    (hw : ∀ g : GaugeGroup, g.IsSimple → ∀ (B : Maxwell.Reference g) (run : Construction g),
      run.Realizes B → SignTest run) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_sign_test
  intro g hg
  obtain ⟨B,run,hr⟩ := pub (source g) hg
  exact ⟨B,run,hr,hw (source g) hg B run hr⟩

end PhaseChoice.Ratio
