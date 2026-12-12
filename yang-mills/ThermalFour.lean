import CutLimit

/-! Four insertions at fixed physical times 0, 2, 4, 6.
The period limit follows the mesh limit. No coincident insertions occur. -/
noncomputable section
namespace Thermal
open WilsonCut YangMills YangMills.Wilson Filter Set
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

def four (C : WilsonFamily g) (v : C.Token) (N p : ℕ) : ℝ :=
  (C.finiteMoment N p (fun _ : Fin 4 => v) (fun i => tick C N p (2*i.val))).re

private def loc : Points 4 :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun a =>
    if a = timeAxis then ((2*i.val : ℕ) : ℝ) else 0

private lemma loc_sep : loc ∈ separated 4 := by
  intro i j hij
  have h := congrArg time hij
  change (if timeAxis = timeAxis then ((2*i.val : ℕ) : ℝ) else 0) =
    (if timeAxis = timeAxis then ((2*j.val : ℕ) : ℝ) else 0) at h
  simp at h
  exact Fin.ext h

private lemma loc_inside {p : ℕ} (hp : 12 < (C.period p).val) :
    loc ∈ periodPatch C p 4 := by
  refine ⟨loc_sep, fun i a => ?_⟩
  have hu : 2 * (2 * i.val : ℝ) < ((C.period p).val : ℝ) := by
    exact_mod_cast (by omega : 2 * (2 * i.val) < (C.period p).val)
  change -((C.period p).val / (2 : ℝ)) < (if a = timeAxis then ((2*i.val : ℕ) : ℝ) else 0) ∧
    (if a = timeAxis then ((2*i.val : ℕ) : ℝ) else 0) < (C.period p).val / (2 : ℝ)
  push_cast
  split <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

private lemma loc_exact {p : ℕ} (hp : 12 < (C.period p).val) (N : ℕ) :
    nodePosition C N p (fun i : Fin 4 => tick C N p (2*i.val)) = loc := by
  ext i a
  have hd : 0 < (C.denominator N).val := (C.denominator N).property
  have hv : 2*i.val * (C.denominator N).val ≤ (C.period p * C.denominator N).val / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    change _ ≤ (C.period p).val * (C.denominator N).val
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  change ((C.denominator N).val : ℝ)⁻¹ * (ZMod.valMinAbs (tick C N p (2*i.val) a) : ℝ) =
    (if a = timeAxis then ((2*i.val : ℕ) : ℝ) else 0)
  by_cases ha : a = timeAxis
  · subst a
    rw [tick, Pi.single_eq_same, ZMod.valMinAbs_natCast_of_le_half hv, if_pos rfl]
    push_cast
    have hn : ((C.denominator N).val : ℝ) ≠ 0 := by positivity
    field_simp
  · simp [tick, ha]
    rfl

theorem four_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (v : C.Token) :
    ∃ b : ℝ, Tendsto (fun x : ℕ × ℕ => four C v x.2 (o x.1)) (atTop.curry atTop) (𝓝 b) := by
  let w : Fin 4 → C.Token := fun _ => v
  let row := fun k => periodValue values (o k) w loc
  have hrs : Tendsto row atTop (𝓝 (T.correlation none (T.project ∘ w) loc)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hc.pointwise 4 w {loc} isCompact_singleton
      (singleton_subset_iff.mpr loc_sep) ε he] with k hk
    exact hk _ (mem_singleton _)
  refine ⟨_, (Complex.continuous_re.tendsto _).comp
    (PhaseChoice.iterated (f := fun k N => C.finiteMoment N (o k) w
      (fun i => tick C N (o k) (2*i.val))) hrs ?_)⟩
  filter_upwards [(C.periodStrict.comp ho).tendsto_atTop.eventually
    (eventually_gt_atTop 12)] with k hk
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ, hd, hev⟩ := hf.fixedPeriod (o k) 4 w {loc} isCompact_singleton
    (singleton_subset_iff.mpr (loc_inside hk)) ε he
  filter_upwards [hev] with N hN
  exact hN _ (mem_singleton _) (fun i => tick C N (o k) (2*i.val))
    (by rw [loc_exact hk, dist_self]; exact hd)

end Thermal
