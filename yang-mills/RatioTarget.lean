import RatioAmplify
import PhasePositive

/-! An equivalent criterion with rational coefficients and a fixed threshold.
The only adjustable integer at a given pair separation is the odd degree.
The spacing, period and mesh indices are then taken arbitrarily far out. -/
noncomputable section
namespace PhaseChoice.Ratio
open YangMills YangMills.Wilson Filter WilsonPair

section
variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

def Criterion (C : WilsonFamily g) (o : ℕ → ℕ) (v : C.Token) : Prop :=
  ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < 1 ∧ ∃ᶠ j in atTop, Pass C o v q j

theorem envelope (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {q : ℝ} (hq : 0 < q) (ht : ∃ᶠ j in atTop, Pass C o v q j) :
    Envelope T (-Real.log q) 0 := by
  apply ht.mono
  intro j hj
  obtain ⟨i,hi⟩ := pass_ratio hf ho hc hv hj
  refine ⟨i,.inr ?_⟩
  rw [neg_neg,Real.exp_log hq]
  exact (sub_neg.mp hi).le

theorem selected_ratios (P : Reconstruction.Phases T) {i : T.Character} {d : ℝ}
    (h : Gap P i d) : ∀ j, D T (density T) i (j+1) ≤ Real.exp (-d) * D T (density T) i j := by
  obtain ⟨_,hp⟩ := density_pairs P i
  have hs := (density_moments P).shape
  have ha (j : ℕ) : D T (density T) i j ≤ D T (density T) i 0 * Real.exp (-d * (j:ℝ)) := by
    refine hp.laplace.bound_of_gap (d := d) (fun k => ?_) j
    apply (Spectral.proj_iff (November.energy (P.phaseTheory i).2.energyMomentum) _
      (Spectral.band_meas d)).mp
    change (P.phaseTheory i).2.energyMomentum.projection _ _ = 0
    unfold Gap at h
    rw [h]
    rfl
  obtain ⟨_,hr⟩ := select_ratio (fun _ : Unit => D T (density T) i)
    (fun _ => continuous_const) (fun _ => hs.nonneg i) (fun _ => hs.decreasing i)
    (fun _ => hs.logconvex i) (K := D T (density T) i 0) (Real.exp_pos (-d))
    (Eventually.frequently (Eventually.of_forall fun j => ⟨(),.inl (by
      rw [← Real.exp_nat_mul,mul_comm (j:ℝ)]
      exact ha j)⟩))
  exact hr

def Tested (run : Construction g) : Prop :=
  ∃ (p : ℕ → ℕ) (hi : StrictMono p) (v : run.family.Token),
    (run.refine p hi).hierarchy.project v = density (run.refine p hi).hierarchy ∧
    Criterion run.family (p ∘ (run.refine p hi).indices) v

theorem tested_envelope {run : Construction g} (hr : run.Realizes B)
    (ht : Tested run) : SomeEnvelope run := by
  obtain ⟨_,_,_,hf,hc⟩ := hr
  obtain ⟨p,hi,v,hv,q,hq,h1,h⟩ := ht
  exact ⟨p,hi,_,_,neg_pos.mpr (Real.log_neg hq h1),
    envelope hf (hi.comp (run.refine p hi).increasing) (hc p hi) hv hq h⟩
end

open November (source)
variable {g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (source g)} {C : WilsonFamily (source g)}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {o : ℕ → ℕ} {T : Hierarchy C}

/-- On any specified Wilson limit and energy-density token, the numerical
test is necessary and sufficient for at least one gapped vacuum sector. -/
theorem criterion_iff_gap (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    {v : C.Token} (hv : T.project v = density T) :
    Criterion C o v ↔ ∃ i d, 0 < d ∧ Gap P i d := by
  constructor
  · rintro ⟨q,hq,h1,h⟩
    exact (envelope_iff_gap hc.reconstruction P).mp
      ⟨_,_,neg_pos.mpr (Real.log_neg hq h1),envelope hf ho hc hv hq h⟩
  rintro ⟨i,d,hd,h⟩
  obtain ⟨q,he,hq⟩ := exists_rat_btwn (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  have hpos := (Real.exp_pos _).trans he
  refine ⟨q,hpos,hq,Eventually.frequently ?_⟩
  filter_upwards [pass_iff hf ho hc hv hpos.le] with j hj
  exact hj.mpr ⟨i,sub_neg.mpr ((selected_ratios P h j).trans_lt
    (mul_lt_mul_of_pos_right he (positive ho hc P i j)))⟩

theorem target_of_one_test
    (input : ∀ g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      g.IsSimple → ∃ (B : Maxwell.Reference (source g)) (run : Construction (source g)),
        run.Realizes B ∧ Tested run) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_envelope
  intro g hg
  obtain ⟨B,run,hr,ht⟩ := input g hg
  exact ⟨B,run,hr,tested_envelope hr ht⟩

theorem target_of_test (pub : November.Published)
    (hw : ∀ g : GaugeGroup, g.IsSimple → ∀ (B : Maxwell.Reference g) (run : Construction g),
      run.Realizes B → Tested run) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_test
  intro g hg
  obtain ⟨B,run,hr⟩ := pub (source g) hg
  exact ⟨B,run,hr,hw (source g) hg B run hr⟩

end PhaseChoice.Ratio
