import ThermalWilson

/-! A sufficient condition involving only the unmarked Wilson action.
The period subsequence can be chosen before extracting the continuum limit,
and each of its periods only needs arbitrarily fine successful meshes. -/
noncomputable section
namespace WilsonStrip
open YangMills YangMills.Wilson WilsonPair Filter

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ} {q : ℝ}

theorem cofinal (L : WilsonData B C) (ev : ∀ p, Even (C.period p).val)
    {v : C.Token} (hr : Reflected C v) (hq : 0 < q) (hq' : q ≤ 1)
    (h : ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, Condition C N (o k) q) :
    ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, Thermal.Control C v q N (o k) := by
  refine h.mono fun k hk => (hk.and_eventually (controls L hr hq hq')).mono ?_
  exact fun N hN => hN.2 (o k) (ev _) hN.1

theorem gap (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    (ev : ∀ p, Even (C.period p).val) (hq : 0 < q) (hq' : q < 1)
    (h : ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, Condition C N (o k) q) :
    CommonGap P (StressGap.width (-Real.log q / 2)) := by
  obtain ⟨v,hv,hr⟩ := reflected_energy hc
  exact Thermal.phase_gap hf ho hc P hv hq hq' (cofinal lattice ev hr hq hq'.le h)

def Pass (C : WilsonFamily g) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    ∃ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, Condition C N p q

theorem decays {run : Construction g} (hr : run.Realizes B) (ht : Pass run.family) :
    Decays run := by
  obtain ⟨q,hq,hq',h⟩ := ht
  obtain ⟨p,hi,hp⟩ := extraction_of_frequently_atTop h
  obtain ⟨traj,L,values,hf,hc⟩ := hr
  have ev (k : ℕ) : Even (run.family.period k).val :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (traj.periodFour k))
  obtain ⟨v,hv,hv'⟩ := reflected_energy (hc p hi)
  have hpass : ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      Condition run.family N ((p ∘ (run.refine p hi).indices) k) q :=
    (Eventually.of_forall fun k => hp ((run.refine p hi).indices k)).frequently
  have hs := Thermal.sparse hf (hi.comp (run.refine p hi).increasing) (hc p hi)
    hv hq hq' (cofinal L ev hv' hq hq'.le hpass)
  exact ⟨p,hi,_,_,half_pos (neg_pos.mpr (Real.log_neg hq hq')),by positivity,hs⟩

theorem target_of_partitions
    (input : ∀ g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      g.IsSimple → ∃ (B : Maxwell.Reference (November.source g))
        (run : Construction (November.source g)), run.Realizes B ∧ Pass run.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_decay
  intro g hg
  obtain ⟨B,run,hr,ht⟩ := input g hg
  exact ⟨B,run,hr,decays hr ht⟩

end WilsonStrip
