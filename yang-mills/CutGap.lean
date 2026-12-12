import CutLoss
import CutLimit
import StressTarget

/-! A physical fractional loss on one finite torus controls the past
on that same torus. Arbitrarily late successful tests, with nested
cofinal quantifiers, therefore suffice for a common mass gap. -/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson MeasureTheory Filter WilsonPair
open scoped Topology
variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ} {v : C.Token} {q : ℝ}

/-- Every quantity here is an unselected expectation on the original
finite Wilson cube. No uniform convergence rate is used. -/
def Fraction (C : WilsonFamily g) (o : ℕ → ℕ) (v : C.Token) (q : ℝ) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    let A := corr C v N (o k)
    (1-q) * delta A (2*n) ≤ delta (delta A) (2*n)

/-- The finite past bound can be applied on the same witnesses before
the mesh and volume limits. -/
theorem cofinal_bound (L : WilsonData B C) (ho : StrictMono o)
    (he : ∀ p, Even (C.period p).val) (hv : Reflected C v)
    (hq : 0 ≤ q) (h : Fraction C o v q) :
    ∃ᶠ n : ℕ in atTop, 1 ≤ n ∧ ∃ᶠ x : ℕ × ℕ in atTop.curry atTop,
      delta (corr C v x.2 (o x.1)) (2*n) ≤ q^(n-1) * corr C v x.2 (o x.1) 2 := by
  refine (h.and_eventually (eventually_ge_atTop 1)).mono ?_
  rintro n ⟨hh,hn⟩
  refine ⟨hn,?_⟩
  rw [frequently_curry_iff]
  have hp := (C.periodStrict.comp ho).tendsto_atTop.eventually
    (eventually_ge_atTop (4*(n+3)))
  refine (hh.and_eventually hp).mono ?_
  rintro k ⟨hk,hk'⟩
  obtain ⟨H,hH⟩ := he (o k)
  change 4*(n+3) ≤ (C.period (o k)).val at hk'
  refine (hk.and_eventually (finite_contraction L hv)).mono ?_
  rintro N ⟨hN,hc⟩
  exact (hc (o k) H (by omega) n hn (by omega)).2.2 q hq hN

theorem geometric (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (he : ∀ p, Even (C.period p).val)
    (hv : T.project v = density T) (hr : Reflected C v)
    (hq : 0 ≤ q) (h : Fraction C o v q) :
    ∃ᶠ n : ℕ in atTop, 1 ≤ n ∧
      (diff (sample T none (density T)) (2*n-1)).re ≤
        q^(n-1) * (sample T none (density T) 1).re := by
  obtain ⟨P⟩ := hc.vacuumSectors
  apply (cofinal_bound lattice ho he hr hq h).mono
  rintro n ⟨hn,h⟩
  have hn' : 1 ≤ 2*n := by omega
  refine ⟨hn,(delta_lower hc.reconstruction P hn').trans ?_⟩
  exact le_of_tendsto_of_tendsto_of_frequently (delta_limit hf ho hc hv hn')
    ((corr_limit hf ho hc hv (n := 2) (by decide)).const_mul _) h

theorem sparse (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (he : ∀ p, Even (C.period p).val)
    (hv : T.project v = density T) (hr : Reflected C v)
    (hq : 0 < q) (h : Fraction C o v q) :
    Sparse T (-Real.log q / 2) (|(sample T none (density T) 1).re| / q) := by
  have ht : Tendsto (fun n : ℕ => 2*n-1) atTop atTop :=
    tendsto_atTop.2 (fun j => (eventually_ge_atTop (j+1)).mono fun n hn => by omega)
  apply ht.frequently
  apply (geometric hf ho hc he hv hr hq.le h).mono
  rintro n ⟨hn,h⟩
  have hi : 1 ≤ 2*n := by omega
  have ht' : -(-Real.log q / 2) * (((2*n-1:ℕ):ℝ) + 1) = (n:ℝ) * Real.log q := by
    rw [Nat.cast_sub hi]
    push_cast
    ring
  rw [ht',Real.exp_nat_mul,Real.exp_log hq]
  refine h.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg hq.le (n-1))).trans_eq ?_)
  conv_rhs => rw [show q^n = q^(n-1)*q by rw [← pow_succ,Nat.sub_add_cancel hn]]
  field_simp

theorem phase_gap (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (he : ∀ p, Even (C.period p).val)
    (P : Reconstruction.Phases T) (hv : T.project v = density T) (hr : Reflected C v)
    (hq : 0 < q) (hq' : q < 1) (h : Fraction C o v q) :
    CommonGap P (StressGap.width (-Real.log q / 2)) :=
  WilsonPair.phase_gap hc.reconstruction P
    (half_pos (neg_pos.mpr (Real.log_neg hq hq'))) (sparse hf ho hc he hv hr hq h)

def Pass (run : Construction g) : Prop :=
  ∃ (p : ℕ → ℕ) (hi : StrictMono p) (v : run.family.Token) (q : ℝ),
    0 < q ∧ q < 1 ∧ (run.refine p hi).hierarchy.project v = density (run.refine p hi).hierarchy ∧
    Reflected run.family v ∧ Fraction run.family (p ∘ (run.refine p hi).indices) v q

theorem decays {run : Construction g} (hr : run.Realizes B) (ht : Pass run) : Decays run := by
  obtain ⟨p,hi,v,q,hq,hq',hv,hrv,h⟩ := ht
  obtain ⟨traj,lattice,values,hf,hc⟩ := hr
  have he (k : ℕ) : Even (run.family.period k).val :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (traj.periodFour k))
  have hs := sparse hf (hi.comp (run.refine p hi).increasing) (hc p hi) he hv hrv hq h
  exact ⟨p,hi,_,_,half_pos (neg_pos.mpr (Real.log_neg hq hq')),div_nonneg (abs_nonneg _) hq.le,hs⟩

theorem target_of_fraction
    (input : ∀ g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      g.IsSimple → ∃ (B : Maxwell.Reference (November.source g))
        (run : Construction (November.source g)), run.Realizes B ∧ Pass run) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_decay
  intro g hg
  obtain ⟨B,run,hr,ht⟩ := input g hg
  exact ⟨B,run,hr,decays hr ht⟩

end WilsonCut
