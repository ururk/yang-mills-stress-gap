import CountMass
import CountUniform

/-! A logarithmic half-period and an unmarked trace ratio growing
strictly slower than the square root of the spatial half-period. -/
noncomputable section
namespace Count
open Thermal WilsonStrip WilsonCut WilsonPair YangMills YangMills.Wilson Filter
open scoped WilsonCut Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ}

def Short (C : WilsonFamily g) (α c : ℝ) (N p : ℕ) : Prop :=
  let H := (C.period p).val/2
  ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ c * Real.log H ∧
    (Z C N p t)^2 < (H:ℝ)^α * Z C N p (2*t)

def Paired (C : WilsonFamily g) (T : Hierarchy C) : Prop :=
  ∃ v w : C.Token, T.project v = density T ∧ Reflected C v ∧ Reflected C w ∧ Symmetry C v w

theorem half_period (ho : StrictMono o) (C : WilsonFamily g) :
    Tendsto (fun k => (C.period (o k)).val/2) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [(C.periodStrict.comp ho).tendsto_atTop.eventually
    (eventually_ge_atTop (n*2))] with k hk
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hk

theorem short_gap (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    (ev : ∀ p, Even (C.period p).val) (hp : Paired C T)
    {α c : ℝ} (ha : 0 ≤ α) (ha' : α < 1/2) (hpos : 0 < c)
    (h : ∃ᶠ k in atTop, ∃ᶠ N in atTop, Short C α c N (o k)) :
    ∃ d : ℝ, 0 < d ∧ CommonGap P d := by
  obtain ⟨v,w,hv,hr,hw,hs⟩ := hp
  obtain ⟨b,hb,hb'⟩ := exists_between (show 2*α < 1 by linarith only [ha'])
  obtain ⟨q,hq,hq',err,he,hplan⟩ := schedules ha hb hpos
  apply step_gap P hf ho hc hv hq hq' he
  have hperiod := half_period ho C
  have hgood := (hperiod.eventually (eventually_ge_atTop 6)).and
    ((hperiod.eventually hplan).and (uniform hf ho hc hv w hb'))
  refine (h.and_eventually hgood).mono ?_
  rintro k ⟨hfine,hlarge,⟨he',hsched⟩,hu⟩
  let H := (C.period (o k)).val/2
  have hH : (C.period (o k)).val = 2*H :=
    (Nat.mul_div_cancel' (even_iff_two_dvd.mp (ev _))).symm
  let _ : NeZero H := ⟨by change 6 ≤ H at hlarge; omega⟩
  have hN := (gram_linear lattice hr hw hs).and ((observed_success lattice hr).and hu)
  refine (hfine.and_eventually hN).mono ?_
  rintro N ⟨ht,hg,hobs,hu'⟩
  have test : Observed H α b c (Z C N (o k)) (alongDiff C v N (o k) H hH) := by
    refine ⟨ht, (hg _ _ hH hlarge).trans ?_⟩
    rw [size,ZMod.card]
    exact hu'
  have hres := hobs _ _ hH hlarge _ _ _ _ _ hq hq'.le he' hsched test
  unfold Success at hres ⊢
  exact hres

/-- With a gapless phase, the effective dimension must grow at least
as fast as any power below one half throughout each logarithmic window. -/
theorem growth (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    (ev : ∀ p, Even (C.period p).val) (hp : Paired C T)
    (hgap : ¬ ∃ d : ℝ, 0 < d ∧ CommonGap P d)
    {α c : ℝ} (ha : 0 ≤ α) (ha' : α < 1/2) (hpos : 0 < c) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      let H := (C.period (o k)).val/2
      ∀ t : ℕ, 0 < t → (t:ℝ) ≤ c * Real.log H →
        (H:ℝ)^α * Z C N (o k) (2*t) ≤ (Z C N (o k) t)^2 := by
  have hn := mt (short_gap hf ho hc P ev hp ha ha' hpos) hgap
  refine (not_frequently.mp hn).mono fun k hk => ?_
  refine (not_frequently.mp hk).mono fun N hN t ht ht' => ?_
  exact le_of_not_gt fun h => hN ⟨t,ht,ht',h⟩

def Window (C : WilsonFamily g) : Prop :=
  ∃ α c : ℝ, 0 ≤ α ∧ α < 1/2 ∧ 0 < c ∧
    ∃ᶠ p in atTop, ∃ᶠ N in atTop, Short C α c N p

def Partners (run : Construction g) : Prop :=
  ∀ p hi, Paired run.family (run.refine p hi).hierarchy

theorem short_decays {run : Construction g} (hr : run.Realizes B)
    (hp : Partners run) (hw : Window run.family) : Decays run := by
  obtain ⟨α,c,ha,ha',hc,h⟩ := hw
  obtain ⟨p,hi,ht⟩ := extraction_of_frequently_atTop h
  obtain ⟨traj,L,V,hf,hd⟩ := hr
  have ev (k : ℕ) : Even (run.family.period k).val :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (traj.periodFour k))
  obtain ⟨P⟩ := (hd p hi).vacuumSectors
  have hsub : ∃ᶠ k in atTop, ∃ᶠ N in atTop, Short run.family α c N (p ((run.refine p hi).indices k)) :=
    (Eventually.of_forall fun k => ht ((run.refine p hi).indices k)).frequently
  have hg := short_gap hf (hi.comp (run.refine p hi).increasing) (hd p hi) P ev
    (hp p hi) ha ha' hc hsub
  exact ⟨p,hi,(sparse_iff_common_gap (hd p hi).reconstruction P).mpr hg⟩

theorem target_of_short
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧ Partners run ∧ Window run.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_decay
  intro G hG
  obtain ⟨B,run,hr,hp,hw⟩ := input G hG
  exact ⟨B,run,hr,short_decays hr hp hw⟩

end Count
