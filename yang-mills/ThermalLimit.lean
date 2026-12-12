import ThermalFour
import CutGap

/-!
A cofinal thermal estimate passes to the continuum by taking the mesh
limit first. The fourth moment only needs a finite limit at its four
fixed, distinct times because its coefficient vanishes with the period.
-/
noncomputable section
namespace Thermal
open WilsonCut YangMills YangMills.Wilson WilsonPair Filter
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ}

def Control (C : WilsonFamily g) (v : C.Token) (q : ℝ) (N p : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2*(n+2) ≤ (C.period p).val / 2 →
    delta (corr C v N p) (2*n) ≤ 2 * q^(n-1) * corr C v N p 2 +
      q^((C.period p).val/2) * (four C v N p + 1)

theorem continuum (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (h : ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, Control C v q N (o k))
    (n : ℕ) (hn : 1 ≤ n) :
    (diff (sample T none (density T)) (2*n-1)).re ≤
      2 * q^(n-1) * (sample T none (density T) 1).re := by
  have hP : Tendsto (fun x : ℕ × ℕ => (C.period (o x.1)).val / 2)
      (atTop.curry atTop) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    rw [eventually_curry_iff]
    filter_upwards [(C.periodStrict.comp ho).tendsto_atTop.eventually
      (eventually_ge_atTop (b*2))] with k hk
    change b*2 ≤ (C.period (o k)).val at hk
    exact Eventually.of_forall fun _ => (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hk
  have hp : Tendsto (fun x : ℕ × ℕ => q ^ ((C.period (o x.1)).val / 2))
      (atTop.curry atTop) (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').comp hP
  obtain ⟨b,hb⟩ := four_limit hf ho hc v
  have right := ((corr_limit hf ho hc hv (n := 2) (by decide)).const_mul
    (2 * q^(n-1))).add (hp.mul (hb.add_const 1))
  rw [zero_mul, add_zero] at right
  have good : ∃ᶠ x : ℕ × ℕ in atTop.curry atTop, Control C v q x.2 (o x.1) :=
    (frequently_curry_iff _).mpr h
  obtain ⟨P⟩ := hc.vacuumSectors
  have hn' : 1 ≤ 2*n := by omega
  refine (delta_lower hc.reconstruction P hn').trans ?_
  apply le_of_tendsto_of_tendsto_of_frequently (delta_limit hf ho hc hv hn') right
  exact (good.and_eventually (hP.eventually (eventually_ge_atTop (2*(n+2))))).mono
    fun _ hx => hx.1 n hn hx.2

theorem sparse (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (h : ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, Control C v q N (o k)) :
    WilsonPair.Sparse T (-Real.log q / 2) (2 * |(sample T none (density T) 1).re| / q) := by
  have ht : Tendsto (fun n : ℕ => 2*n-1) atTop atTop :=
    tendsto_atTop.2 (fun j => (eventually_ge_atTop (j+1)).mono fun n hn => by omega)
  apply ht.frequently
  apply (eventually_ge_atTop 1).frequently.mono
  intro n hn
  have hi : 1 ≤ 2*n := by omega
  have he : -(-Real.log q / 2) * (((2*n-1:ℕ):ℝ) + 1) = (n:ℝ) * Real.log q := by
    rw [Nat.cast_sub hi]
    push_cast
    ring
  rw [he, Real.exp_nat_mul, Real.exp_log hq]
  refine (continuum hf ho hc hv hq hq' h n hn).trans ?_
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans_eq ?_
  conv_rhs => rw [show q^n = q^(n-1)*q by rw [← pow_succ,Nat.sub_add_cancel hn]]
  field_simp

theorem phase_gap (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    {v : C.Token} (hv : T.project v = density T) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (h : ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, Control C v q N (o k)) :
    CommonGap P (StressGap.width (-Real.log q / 2)) :=
  WilsonPair.phase_gap hc.reconstruction P
    (half_pos (neg_pos.mpr (Real.log_neg hq hq'))) (sparse hf ho hc hv hq hq' h)

end Thermal
