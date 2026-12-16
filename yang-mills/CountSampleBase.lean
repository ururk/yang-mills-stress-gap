import CountMoments

/-! Fixed spatial offsets on any finite set of distinct integer time slices.
The ordered Wilson limit is taken through exact lattice nodes. -/
noncomputable section
namespace Count
open WilsonCut YangMills YangMills.Wilson WilsonPair Filter Set
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ}

def hop (C : WilsonFamily g) (N p : ℕ) : Site (C.period p * C.denominator N) :=
  Pi.single (0:Axis) (↑(2*(C.denominator N).val:ℕ))

theorem hop_time (C : WilsonFamily g) (N p : ℕ) : hop C N p timeAxis = 0 := by
  exact Pi.single_eq_of_ne (show timeAxis ≠ 0 by decide) _

variable {k : ℕ}

private def slot (t : Fin k → ℕ) (σ : Fin k → Bool) (i : Fin k) (a : Axis) : ℕ :=
  if a = timeAxis then t i else if a = 0 ∧ σ i then 2 else 0

def sampled (t : Fin k → ℕ) (σ : Fin k → Bool) : Points k :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun a => (slot t σ i a : ℝ)

private theorem sampled_sep {t : Fin k → ℕ} (ht : Function.Injective t) (σ : Fin k → Bool) :
    sampled t σ ∈ separated k := by
  intro i j hij
  have he := congrArg time hij
  change (slot t σ i timeAxis : ℝ) = (slot t σ j timeAxis : ℝ) at he
  exact ht (by simpa [slot] using he)

private theorem sampled_inside {t : Fin k → ℕ} (ht : Function.Injective t) (σ : Fin k → Bool)
    {p : ℕ} (h : ∀ i a, 2 * slot t σ i a < (C.period p).val) :
    sampled t σ ∈ periodPatch C p k := by
  refine ⟨sampled_sep ht σ, fun i a => ?_⟩
  have hi : 2 * (slot t σ i a : ℝ) < ((C.period p).val:ℝ) := by exact_mod_cast h i a
  change -((C.period p).val / (2:ℝ)) < (slot t σ i a : ℝ) ∧
    (slot t σ i a : ℝ) < (C.period p).val / (2:ℝ)
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (slot t σ i a)]

private theorem coords (l : ℕ+) (d : ℕ) (t : Fin k → ℕ) (σ : Fin k → Bool) (i : Fin k) (a : Axis) :
    ((if σ i then (Pi.single (0:Axis) (↑(2*d:ℕ)) : Site l) else 0) +
      (Pi.single timeAxis (↑(t i * d : ℕ)) : Site l)) a = ↑(slot t σ i a * d) := by
  have he : timeAxis ≠ 0 := by decide
  rw [Pi.add_apply]
  by_cases ha : a = timeAxis
  · subst a
    split <;> simp [slot,he]
  by_cases hb : a = 0
  · subst a
    cases hs : σ i <;> simp [slot,ha,hs]
  cases hs : σ i <;> simp [slot,ha,hb,hs]

private theorem sampled_pos (t : Fin k → ℕ) (σ : Fin k → Bool) {p : ℕ}
    (h : ∀ i a, 2 * slot t σ i a < (C.period p).val) (N : ℕ) :
    nodePosition C N p (fun i => (if σ i then hop C N p else 0) + tick C N p (t i)) =
      sampled t σ := by
  ext i a
  have hv : slot t σ i a * (C.denominator N).val ≤ (C.period p * C.denominator N).val / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    change _ ≤ (C.period p).val * (C.denominator N).val
    rw [mul_right_comm,mul_comm (slot t σ i a) 2]
    exact Nat.mul_le_mul_right _ (h i a).le
  have he : ((if σ i then hop C N p else 0) + tick C N p (t i)) a =
      ↑(slot t σ i a * (C.denominator N).val) :=
    coords (C.period p * C.denominator N) (C.denominator N).val t σ i a
  change ((C.denominator N).val : ℝ)⁻¹ *
      (ZMod.valMinAbs (((if σ i then hop C N p else 0) + tick C N p (t i)) a) : ℝ) =
    (slot t σ i a : ℝ)
  rw [he,ZMod.valMinAbs_natCast_of_le_half hv]
  push_cast
  have hd : 0 < ((C.denominator N).val:ℝ) := by exact_mod_cast (C.denominator N).property
  field_simp

theorem sampled_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (v : C.Token) {t : Fin k → ℕ}
    (ht : Function.Injective t) (σ : Fin k → Bool) :
    Tendsto (fun x : ℕ × ℕ => (C.finiteMoment x.2 (o x.1) (fun _ : Fin k => v)
      (fun i => (if σ i then hop C x.2 (o x.1) else 0) + tick C x.2 (o x.1) (t i))).re)
      (atTop.curry atTop) (𝓝 (T.correlation none (fun _ => T.project v) (sampled t σ)).re) := by
  let w : Fin k → C.Token := fun _ => v
  let row := fun j => periodValue values (o j) w (sampled t σ)
  have hrs : Tendsto row atTop (𝓝 (T.correlation none (T.project ∘ w) (sampled t σ))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hc.pointwise k w {sampled t σ} isCompact_singleton
      (singleton_subset_iff.mpr (sampled_sep ht σ)) ε he] with j hj
    exact hj _ (mem_singleton _)
  refine (Complex.continuous_re.tendsto _).comp
    (PhaseChoice.iterated (f := fun j N => C.finiteMoment N (o j) w
      (fun i => (if σ i then hop C N (o j) else 0) + tick C N (o j) (t i))) hrs ?_)
  have hev : ∀ᶠ j in atTop, ∀ i a, 2 * slot t σ i a < (C.period (o j)).val :=
    eventually_all.2 fun i => eventually_all.2 fun a =>
      (C.periodStrict.comp ho).tendsto_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hev] with j hj
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hmesh⟩ := hf.fixedPeriod (o j) k w {sampled t σ} isCompact_singleton
    (singleton_subset_iff.mpr (sampled_inside ht σ hj)) ε he
  filter_upwards [hmesh] with N hN
  exact hN _ (mem_singleton _) _
    (by rw [sampled_pos t σ hj,dist_self]; exact hd)

end Count
