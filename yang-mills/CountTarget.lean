import CountWilson

/-! Passage to the measured hierarchy along one allowed refinement. -/
noncomputable section
namespace Count
open WilsonPair YangMills YangMills.Wilson Filter
open scoped Topology

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ}

def Along (C : WilsonFamily g) (hr : WilsonRegularity C) (o : ℕ → ℕ) (T : Hierarchy C) : Prop :=
  ∃ v : C.Token, T.project v = density T ∧ Reflected C v ∧
    ∃ α b c : ℝ, 0 ≤ α ∧ 2*α < b ∧ 0 < c ∧
      ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, AtVolume C hr v α b c N (o k)

theorem decay (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (ev : ∀ p, Even (C.period p).val)
    (h : Along C lattice.regular o T) :
    ∃ m K : ℝ, 0 < m ∧ 0 ≤ K ∧ Sparse T m K := by
  obtain ⟨v,hv,hr,α,b,c,ha,hb,hd,hp⟩ := h
  obtain ⟨q,hq,hq',err,he,hctrl⟩ := controls lattice hr ev ha hb hd
  have hgood : ∃ᶠ k in atTop, ∃ᶠ N in atTop, Control C v q err N (o k) := by
    refine (hp.and_eventually (ho.tendsto_atTop.eventually hctrl)).mono ?_
    intro k hk
    exact (hk.1.and_eventually hk.2).mono fun N hN => hN.2 hN.1
  have hs := Count.sparse hf ho hc hv hq hq' he hgood
  exact ⟨_,_,half_pos (neg_pos.mpr (Real.log_neg hq hq')),by positivity,hs⟩

theorem gap (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    (ev : ∀ p, Even (C.period p).val) (h : Along C lattice.regular o T) :
    ∃ d : ℝ, 0 < d ∧ CommonGap P d := by
  obtain ⟨m,K,hm,_,hs⟩ := decay hf ho hc ev h
  exact ⟨_,StressGap.width_pos hm,phase_gap hc.reconstruction P hm hs⟩

def Pass (run : Construction g) : Prop :=
  ∃ (hr : WilsonRegularity run.family) (p : ℕ → ℕ) (hi : StrictMono p),
    Along run.family hr (p ∘ (run.refine p hi).indices) (run.refine p hi).hierarchy

theorem decays {run : Construction g} (hr : run.Realizes B) (ht : Pass run) :
    Decays run := by
  obtain ⟨traj,L,V,hf,hc⟩ := hr
  have ev (k : ℕ) : Even (run.family.period k).val :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (traj.periodFour k))
  obtain ⟨_,p,hi,h⟩ := ht
  exact ⟨p,hi,decay hf (hi.comp (run.refine p hi).increasing) (hc p hi) ev h⟩

theorem target
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧ Pass run) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_decay
  intro G hG
  obtain ⟨B,run,hr,ht⟩ := input G hG
  exact ⟨B,run,hr,decays hr ht⟩

end Count
