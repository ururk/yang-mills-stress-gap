import CutGap
import CutVariational

/-! A two-slice variational test for physical decay. Every competitor is a
continuous function of the fixed spatial links on the original finite torus. -/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson MeasureTheory Filter WilsonPair

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {v : C.Token} {o : ℕ → ℕ} {q : ℝ}

/-- The first forward difference of the insertion within the positive half. -/
def mark (C : WilsonFamily g) (v : C.Token) (N p n : ℕ) :
    Configuration g (C.period p * C.denominator N) → ℂ :=
  C.insertion N p v (tick C N p n) - C.insertion N p v (tick C N p (n+2))

def Compare (C : WilsonFamily g) (v : C.Token) (q : ℝ) (N p n : ℕ) : Prop :=
  let F := mark C v N p n
  let G := F - mark C v N p (n+2)
  ∀ Y, Continuous Y → Boundary Y → ∃ X, Continuous X ∧ Boundary X ∧
    (1-q) * score C.haar (C.beta N p) F Y ≤ score C.haar (C.beta N p) G X

theorem compare_delta (L : WilsonData B C) (hv : Reflected C v) (hq : q ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ p H : ℕ, (C.period p).val = 2*H →
      ∀ n : ℕ, 1 ≤ n → n+4 < H →
        let A := corr C v N p
        Compare C v q N p n ↔ (1-q) * delta A (2*n) ≤ delta (delta A) (2*n) := by
  let := C.probability
  let := C.invariantHaar
  filter_upwards [hv,local_time L.regular v] with N hr hu
  intro p H h n hn hH
  have hl : Even (C.period p * C.denominator N).val := by
    change Even ((C.period p).val * (C.denominator N).val)
    rw [h]
    exact (even_two.mul_right H).mul_right _
  let s := rawStates L hr hu p h
  let t := s.difference
  let u := t.difference
  have htest := compare_iff C.haar hl (C.beta N p) (t.cont n) (u.cont n)
    (t.half n hn (by omega)) (u.half n hn (by omega)) (sub_nonneg.mpr hq)
  rw [t.cross,u.cross,← two_mul] at htest
  exact htest

def BoundaryTest (C : WilsonFamily g) (o : ℕ → ℕ) (v : C.Token) (q : ℝ) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, Compare C v q N (o k) n

theorem boundary_iff (L : WilsonData B C) (ho : StrictMono o) (he : ∀ p, Even (C.period p).val)
    (hv : Reflected C v) (hq : q ≤ 1) : BoundaryTest C o v q ↔ Fraction C o v q := by
  have hlarge (n : ℕ) := (C.periodStrict.comp ho).tendsto_atTop.eventually
    (eventually_gt_atTop (2*(n+4)))
  unfold BoundaryTest Fraction
  apply Filter.frequently_congr
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply Filter.frequently_congr
  filter_upwards [hlarge n] with k hk
  obtain ⟨H,h⟩ := he (o k)
  change 2*(n+4) < (C.period (o k)).val at hk
  apply Filter.frequently_congr
  filter_upwards [compare_delta L hv hq] with N hN
  exact hN (o k) H (by omega) n hn (by omega)

def Predicts (run : Construction g) : Prop :=
  ∃ (p : ℕ → ℕ) (hi : StrictMono p) (v : run.family.Token) (q : ℝ),
    0 < q ∧ q < 1 ∧ (run.refine p hi).hierarchy.project v = density (run.refine p hi).hierarchy ∧
    Reflected run.family v ∧ BoundaryTest run.family (p ∘ (run.refine p hi).indices) v q

theorem predicts_iff {run : Construction g} (hr : run.Realizes B) :
    Predicts run ↔ Pass run := by
  obtain ⟨traj,lattice,_,_,_⟩ := hr
  have he (k : ℕ) : Even (run.family.period k).val :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (traj.periodFour k))
  constructor
  · rintro ⟨p,hi,v,q,hq,hq',hv,hrv,h⟩
    exact ⟨p,hi,v,q,hq,hq',hv,hrv,
      (boundary_iff lattice (hi.comp (run.refine p hi).increasing) he hrv hq'.le).mp h⟩
  rintro ⟨p,hi,v,q,hq,hq',hv,hrv,h⟩
  exact ⟨p,hi,v,q,hq,hq',hv,hrv,
    (boundary_iff lattice (hi.comp (run.refine p hi).increasing) he hrv hq'.le).mpr h⟩

theorem target_of_prediction
    (input : ∀ g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      g.IsSimple → ∃ (B : Maxwell.Reference (November.source g))
        (run : Construction (November.source g)), run.Realizes B ∧ Predicts run) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_fraction
  intro g hg
  obtain ⟨B,run,hr,ht⟩ := input g hg
  exact ⟨B,run,hr,(predicts_iff hr).mp ht⟩

end WilsonCut
