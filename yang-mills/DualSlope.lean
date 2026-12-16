import DualSplit

/-! After using the even part of a pair, the mixed axial costs are
bounded by the sum of the two reflected endpoint costs. -/
noncomputable section
namespace Count
open Thermal WilsonCut YangMills YangMills.Wilson WilsonPair Filter
open scoped Topology WilsonCut

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ}

def both (C : WilsonFamily g) (r s : C.Token) (N p j : ℕ) :=
  corr C r N p (2*j) + corr C s N p (2*j)

def ends (C : WilsonFamily g) (v r s : C.Token) (N p : ℕ) :=
  3 * curvature (track C v N p) 1 + 8 * (both C r s N p 1 - both C r s N p 2)

theorem both_majorant (L : WilsonData B C) {r s : C.Token}
    (hr : Reflected C r) (hs : Reflected C s) :
    ∀ᶠ N in atTop, ∀ (p H : ℕ) (hH : (C.period p).val = 2*H), 6 ≤ H →
      ∀ (j n : ℕ), 1 ≤ n → n+3 ≤ H →
      |curvature (fun i => alongPair C r N p H hH (j:ZMod H) i -
        alongPair C s N p H hH (j:ZMod H) i) n| ≤ curvature (both C r s N p) n := by
  filter_upwards [axis_majorant L hr,axis_majorant L hs] with N h₁ h₂ p H hH hh j n hn hi
  let x := atSite C N p H hH (j:ZMod H)
  have hx : x timeAxis = 0 := atSite_time C N p H hH _
  have h := add_le_add (h₁ p H hH hh x hx n hn hi) (h₂ p H hH hh x hx n hn hi)
  have he := (abs_sub _ _).trans h
  unfold alongPair both curvature
  unfold curvature at he
  refine le_trans ?_ (he.trans ?_)
  · apply le_of_eq
    apply congrArg (abs : ℝ → ℝ)
    unfold x
    ring
  · apply le_of_eq
    ring

private theorem dominate_both {X : Type} {l : Filter X} {a b : ℝ} {f H : X → ℝ}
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

theorem uniform_both (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    (r s : C.Token) {b : ℝ} (hb : b < 1) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop, let H := (C.period (o k)).val/2
      (H:ℝ)*(ends C v r s N (o k))^2 ≤ (H:ℝ)^(-b)*(H:ℝ)^2 := by
  have hH : Tendsto (fun x : ℕ × ℕ => (((C.period (o x.1)).val / 2 : ℕ):ℝ))
      (atTop.curry atTop) atTop :=
    tendsto_natCast_atTop_atTop.comp (period_tends ho C)
  have hf' := ((curvature_limit hf ho hc hv (n:=1) le_rfl).const_mul 3).add
    ((((token_limit hf ho hc r (n:=2) (by decide)).add
      (token_limit hf ho hc s (n:=2) (by decide))).sub
      ((token_limit hf ho hc r (n:=4) (by decide)).add
      (token_limit hf ho hc s (n:=4) (by decide)))).const_mul 8)
  simpa only [eventually_curry_iff] using! dominate_both hf' hH hb

end Count
