import CountTrack

/-! The extra term in the state-counting estimate need only tend to zero. -/
noncomputable section
namespace Count
open Thermal WilsonCut YangMills YangMills.Wilson WilsonPair Filter
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ}

theorem period_tends (ho : StrictMono o) (C : WilsonFamily g) :
    Tendsto (fun x : ℕ × ℕ => (C.period (o x.1)).val / 2)
      (atTop.curry atTop) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    rw [eventually_curry_iff]
    filter_upwards [(C.periodStrict.comp ho).tendsto_atTop.eventually
      (eventually_ge_atTop (b*2))] with k hk
    change b*2 ≤ (C.period (o k)).val at hk
    exact Eventually.of_forall fun _ => (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hk

theorem continuum_step (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {q : ℝ} (_hq : 0 < q) (_hq' : q < 1)
    {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0))
    (h : ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, Success C v q err N (o k))
    (n : ℕ) (hn : 1 ≤ n) :
    second T none 2 (2*n-1) ≤
      2 * q^(n-1) * samples T 1 := by
  have hP := period_tends ho C
  have hp : Tendsto (fun x : ℕ × ℕ => err ((C.period (o x.1)).val / 2))
      (atTop.curry atTop) (𝓝 0) :=
    he.comp hP
  obtain ⟨b,hb⟩ := fourth_limit hf ho hc v
  have right := ((track_limit hf ho hc hv (n := 1) (by decide)).const_mul
    (2 * q^(n-1))).add (hp.mul (hb.add_const 2))
  rw [zero_mul, add_zero] at right
  have good : ∃ᶠ x : ℕ × ℕ in atTop.curry atTop, Success C v q err x.2 (o x.1) :=
    (frequently_curry_iff _).mpr h
  obtain ⟨P⟩ := hc.vacuumSectors
  refine (samples_lower hc.reconstruction P hn).trans ?_
  apply le_of_tendsto_of_tendsto_of_frequently (curvature_limit hf ho hc hv hn) right
  exact (good.and_eventually (hP.eventually (eventually_ge_atTop (2*(n+2))))).mono
    fun _ hx => hx.1 n hn hx.2

theorem step_gap (P : Reconstruction.Phases T) (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0))
    (h : ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, Success C v q err N (o k)) :
    ∃ d : ℝ, 0 < d ∧ CommonGap P d := by
  have hm := half_pos (neg_pos.mpr (Real.log_neg hq hq'))
  refine ⟨_,StressGap.width_pos hm,
    response_gap hc.reconstruction P (by norm_num : (0:ℝ) < 2) hm
      (K:=2 * |samples T 1| / q) ?_⟩
  have ht : Tendsto (fun n : ℕ => 2*n-1) atTop atTop :=
    tendsto_atTop.2 (fun j => (eventually_ge_atTop (j+1)).mono fun n hn => by omega)
  apply ht.frequently
  apply (eventually_ge_atTop 1).frequently.mono
  intro n hn
  have hi : 1 ≤ 2*n := by omega
  have hexp : -(-Real.log q / 2) * (((2*n-1:ℕ):ℝ) + 1) = (n:ℝ) * Real.log q := by
    rw [Nat.cast_sub hi]
    push_cast
    ring
  have hle : q^n ≤ Real.exp (-(-Real.log q / 2) * ((2*n-1:ℕ):ℝ)) := by
    rw [← Real.exp_log hq,← Real.exp_nat_mul,Real.log_exp]
    apply Real.exp_le_exp.mpr
    linarith only [hexp,Real.log_neg hq hq']
  refine (continuum_step hf ho hc hv hq hq' he h n hn).trans ?_
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * |samples T 1| / q))
  apply le_of_eq
  conv_rhs => rw [show q^n = q^(n-1)*q by rw [← pow_succ,Nat.sub_add_cancel hn]]
  field_simp

end Count
