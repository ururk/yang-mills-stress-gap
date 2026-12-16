import DualGram
import CountTwoBoxes

/-! A swap of the microscopic family is enough. No axis compatibility
of the continuum projection or reflected lift of the partner is required. -/
noncomputable section
namespace Count
open Thermal WilsonStrip WilsonCut WilsonPair YangMills YangMills.Wilson Filter
open scoped WilsonCut Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ}

def Rotates (C : WilsonFamily g) : Prop :=
  ∀ v : C.Token, ∃ w, Symmetry C v w

theorem rotated_gap (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    (ev : ∀ p, Even (C.period p).val) (hp : Rotates C)
    {α c : ℝ} (ha : 0 ≤ α) (ha' : α < 1/2) (hpos : 0 < c)
    (h : ∃ᶠ k in atTop, ∃ᶠ N in atTop, Short C α c N (o k)) :
    ∃ d : ℝ, 0 < d ∧ CommonGap P d := by
  obtain ⟨v,hv,hr⟩ := reflected_energy hc
  obtain ⟨w,hw⟩ := hp v
  obtain ⟨r,s,hr',hs,hparts⟩ := split_token lattice w
  obtain ⟨b,hb,hb'⟩ := exists_between (show 2*α < 1 by linarith only [ha'])
  obtain ⟨q,hq,hq',err,he,hplan⟩ := schedules ha hb hpos
  apply step_gap P hf ho hc hv hq hq' he
  have hperiod := half_period ho C
  have hgood := (hperiod.eventually (eventually_ge_atTop 6)).and
    ((hperiod.eventually hplan).and (uniform_both hf ho hc hv r s hb'))
  refine (h.and_eventually hgood).mono ?_
  rintro k ⟨hfine,hlarge,⟨he',hsched⟩,hu⟩
  let H := (C.period (o k)).val/2
  have hH : (C.period (o k)).val = 2*H :=
    (Nat.mul_div_cancel' (even_iff_two_dvd.mp (ev _))).symm
  let _ : NeZero H := ⟨by change 6 ≤ H at hlarge; omega⟩
  have hN := (dual_gram lattice hr hw hr' hs hparts).and ((observed_success lattice hr).and hu)
  refine (hfine.and_eventually hN).mono ?_
  rintro N ⟨ht,hg,hobs,hu'⟩
  have test : Observed H α b c (Z C N (o k)) (alongDiff C v N (o k) H hH) := by
    refine ⟨ht, (hg _ _ hH hlarge).trans ?_⟩
    rw [size,ZMod.card]
    exact hu'
  have hres := hobs _ _ hH hlarge _ _ _ _ _ hq hq'.le he' hsched test
  unfold Success at hres ⊢
  exact hres

/-- Without a common gap, the effective dimension must grow at least
as fast as any power below one half throughout each logarithmic window. -/
theorem rotated_growth (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    (ev : ∀ p, Even (C.period p).val) (hp : Rotates C)
    (hgap : ¬ ∃ d : ℝ, 0 < d ∧ CommonGap P d)
    {α c : ℝ} (ha : 0 ≤ α) (ha' : α < 1/2) (hpos : 0 < c) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      let H := (C.period (o k)).val/2
      ∀ t : ℕ, 0 < t → (t:ℝ) ≤ c * Real.log H →
        (H:ℝ)^α * Z C N (o k) (2*t) ≤ (Z C N (o k) t)^2 := by
  have hn := mt (rotated_gap hf ho hc P ev hp ha ha' hpos) hgap
  refine (not_frequently.mp hn).mono fun k hk => ?_
  refine (not_frequently.mp hk).mono fun N hN t ht ht' => ?_
  exact le_of_not_gt fun h => hN ⟨t,ht,ht',h⟩

theorem rotated_decays {run : Construction g} (hr : run.Realizes B)
    (hp : Rotates run.family) (hw : Window run.family) : Decays run := by
  obtain ⟨α,c,ha,ha',hc,h⟩ := hw
  obtain ⟨p,hi,ht⟩ := extraction_of_frequently_atTop h
  obtain ⟨traj,L,V,hf,hd⟩ := hr
  have ev (k : ℕ) : Even (run.family.period k).val :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (traj.periodFour k))
  obtain ⟨P⟩ := (hd p hi).vacuumSectors
  have hsub : ∃ᶠ k in atTop, ∃ᶠ N in atTop, Short run.family α c N (p ((run.refine p hi).indices k)) :=
    (Eventually.of_forall fun k => ht ((run.refine p hi).indices k)).frequently
  have hg := rotated_gap hf (hi.comp (run.refine p hi).increasing) (hd p hi) P ev
    hp ha ha' hc hsub
  exact ⟨p,hi,(sparse_iff_common_gap (hd p hi).reconstruction P).mpr hg⟩

theorem boxes_decay {run : Construction g} (hr : run.Realizes B)
    (hp : Rotates run.family) (hb : TwoBoxes run.family) : Decays run := by
  have ev (p : ℕ) : Even (run.family.period p).val :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (hr.1.periodFour p))
  exact rotated_decays hr hp ((box_test _ ev).mpr hb)

theorem target_of_rotation
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)),
          run.Realizes B ∧ Rotates run.family ∧ TwoBoxes run.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_decay
  intro G hG
  obtain ⟨B,run,hr,hp,hb⟩ := input G hG
  exact ⟨B,run,hr,boxes_decay hr hp hb⟩

end Count
