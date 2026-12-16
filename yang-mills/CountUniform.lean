import CountTrackLimit

/-! The three contact positions and the two end slopes are controlled by
fixed physical samples. Their squared cost is eventually below any
positive power of the length of the ring. -/
noncomputable section
namespace Count
open Thermal WilsonCut YangMills YangMills.Wilson WilsonPair Filter
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ}

def endpoint (C : WilsonFamily g) (v w : C.Token) (N p : ℕ) :=
  3*curvature (track C v N p) 1 + 8*(corr C w N p 2 - corr C w N p 4)

theorem token_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (w : C.Token) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℕ × ℕ => corr C w x.2 (o x.1) n) (atTop.curry atTop)
      (𝓝 (sample T none (T.project w) (n-1)).re) := by
  obtain ⟨row,hw,he⟩ := WilsonPair.point hf ho hc w (n-1)
  have ht := PhaseChoice.iterated (f := fun k => raw C w (n-1) (o k)) he hw
  apply ((Complex.continuous_re.tendsto _).comp ht).congr
  intro x
  simp only [Function.comp_apply, corr, ← tick_raw, Nat.sub_add_cancel hn]

theorem endpoint_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    (w : C.Token) :
    Tendsto (fun x : ℕ × ℕ => endpoint C v w x.2 (o x.1)) (atTop.curry atTop)
      (𝓝 (3*curvature (samples T) 1 +
        8*((sample T none (T.project w) 1).re - (sample T none (T.project w) 3).re))) :=
  ((curvature_limit hf ho hc hv (n:=1) le_rfl).const_mul 3).add
    (((token_limit hf ho hc w (n:=2) (by decide)).sub
      (token_limit hf ho hc w (n:=4) (by decide))).const_mul 8)

private theorem dominate {X : Type} {l : Filter X} {a b : ℝ} {f H : X → ℝ}
    (hf : Tendsto f l (𝓝 a)) (hH : Tendsto H l atTop) (hb : b < 1) :
    ∀ᶠ x in l, H x * (f x)^2 ≤ (H x)^(-b) * (H x)^2 := by
  have hp : Tendsto (fun x => H x ^ (1-b)) l atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb)).comp hH
  filter_upwards [hH.eventually (eventually_gt_atTop 0),
    (hf.pow 2).eventually (gt_mem_nhds (show a^2 < a^2+1 by linarith)),
    hp.eventually (eventually_ge_atTop (a^2+1))] with x hx hl hu
  refine (mul_le_mul_of_nonneg_left (hl.le.trans hu) hx.le).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
  ring

theorem uniform (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    (w : C.Token) {b : ℝ} (hb : b < 1) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop, let H := (C.period (o k)).val/2
      (H:ℝ)*(endpoint C v w N (o k))^2 ≤ (H:ℝ)^(-b)*(H:ℝ)^2 := by
  have hH : Tendsto (fun x : ℕ × ℕ => (((C.period (o x.1)).val / 2 : ℕ):ℝ))
      (atTop.curry atTop) atTop :=
    tendsto_natCast_atTop_atTop.comp (period_tends ho C)
  simpa only [eventually_curry_iff] using dominate (endpoint_limit hf ho hc hv w) hH hb

end Count
