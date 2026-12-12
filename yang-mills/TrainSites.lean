import WilsonPair

/-! A finite Wilson observable for each separated word at nonnegative integral sites.
Once the physical period is large enough, all sites are realized exactly at every
mesh size. The period may depend on the whole word, including its train spacing. -/

noncomputable section
namespace PhaseChoice
open YangMills YangMills.Wilson
open Filter Set
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

private def locations (w : ObservablePhases.Word C) : Points w.length :=
  WithLp.toLp 2 fun i => (w.get i).1

private def wordSites (C : WilsonFamily g) (w : ObservablePhases.Word C) (p N : ℕ) :
    Fin w.length → Site (C.period p * C.denominator N) :=
  fun i a => (↑(⌊(w.get i).1 a⌋₊ * (C.denominator N).val) : ZMod _)

/-- Evaluate all tokens jointly in a single finite Wilson expectation. -/
def finiteRead (C : WilsonFamily g) (w : ObservablePhases.Word C) (p N : ℕ) : ℂ :=
  C.finiteMoment N p (fun i : Fin w.length => (w.get i).2) (wordSites C w p N)

private lemma locations_separated (w : ObservablePhases.Word C)
    (hw : (w.map Prod.fst).Nodup) : locations w ∈ separated w.length := by
  intro i j hij
  change (w.get i).1 = (w.get j).1 at hij
  apply Fin.ext
  apply (hw.getElem_inj_iff (i := i.val) (j := j.val) (hi := by simp) (hj := by simp)).mp
  simpa only [List.getElem_map, List.get_eq_getElem] using hij

private lemma locations_inside (w : ObservablePhases.Word C)
    (hw : (w.map Prod.fst).Nodup)
    (hn : ∀ x ∈ w, ∀ a, ∃ q : ℕ, x.1 a = (q : ℝ))
    {p : ℕ} (h : ∀ (i : Fin w.length) (a : Axis),
      2 * ⌊(w.get i).1 a⌋₊ < (C.period p).val) :
    locations w ∈ periodPatch C p w.length := by
  refine ⟨locations_separated w hw, fun i a => ?_⟩
  change -((C.period p).val / (2 : ℝ)) < (w.get i).1 a ∧
    (w.get i).1 a < (C.period p).val / (2 : ℝ)
  obtain ⟨q, hq⟩ := hn (w.get i) (List.get_mem w i) a
  have hi := h i a
  rw [hq, Nat.floor_natCast] at hi
  have he : 2 * (q : ℝ) < ((C.period p).val : ℝ) := by exact_mod_cast hi
  rw [hq]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) q]

private lemma locations_exact (w : ObservablePhases.Word C)
    (hn : ∀ x ∈ w, ∀ a, ∃ q : ℕ, x.1 a = (q : ℝ))
    {p : ℕ} (h : ∀ (i : Fin w.length) (a : Axis),
      2 * ⌊(w.get i).1 a⌋₊ < (C.period p).val) (N : ℕ) :
    nodePosition C N p (wordSites C w p N) = locations w := by
  ext i a
  obtain ⟨q, hq⟩ := hn (w.get i) (List.get_mem w i) a
  have hi := h i a
  rw [hq, Nat.floor_natCast] at hi
  have hd : 0 < (C.denominator N).val := (C.denominator N).property
  have hv : q * (C.denominator N).val ≤ (C.period p * C.denominator N).val / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    change _ ≤ (C.period p).val * (C.denominator N).val
    rw [mul_right_comm, mul_comm q 2]
    exact Nat.mul_le_mul_right _ hi.le
  change ((C.denominator N).val : ℝ)⁻¹ * ((ZMod.valMinAbs
    (↑(⌊(w.get i).1 a⌋₊ * (C.denominator N).val) : ZMod (C.period p * C.denominator N).val)) : ℝ)
      = (w.get i).1 a
  rw [hq, Nat.floor_natCast, ZMod.valMinAbs_natCast_of_le_half hv]
  push_cast
  have hd' : ((C.denominator N).val : ℝ) ≠ 0 := by positivity
  field_simp

/-- Mesh refinement precedes growth of the physical period, for each fixed word. -/
theorem ordered_read (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (w : ObservablePhases.Word C)
    (hw : (w.map Prod.fst).Nodup) (hn : ∀ x ∈ w, ∀ a, ∃ q : ℕ, x.1 a = (q : ℝ)) :
    WilsonPair.Ordered (fun k => finiteRead C w (o k)) (ObservablePhases.read T none w) := by
  let v : Fin w.length → C.Token := fun i => (w.get i).2
  have hs : {locations w} ⊆ (separated w.length : Set (Points w.length)) :=
    singleton_subset_iff.mpr (locations_separated w hw)
  refine ⟨fun k => periodValue values (o k) v (locations w), ?_, ?_⟩
  · have ht := (C.periodStrict.comp ho).tendsto_atTop
    have hev : ∀ᶠ k in atTop, ∀ (i : Fin w.length) (a : Axis),
        2 * ⌊(w.get i).1 a⌋₊ < (C.period (o k)).val :=
      eventually_all.2 fun i => eventually_all.2 fun a =>
        ht.eventually (eventually_gt_atTop (2 * ⌊(w.get i).1 a⌋₊))
    filter_upwards [hev] with k hk
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨δ, hd, hmesh⟩ := hf.fixedPeriod (o k) w.length v {locations w} isCompact_singleton
      (singleton_subset_iff.mpr (locations_inside w hw hn hk)) ε he
    filter_upwards [hmesh] with N hN
    exact hN _ (mem_singleton _) (wordSites C w (o k) N)
      (by rw [locations_exact w hn hk, dist_self]; exact hd)
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hc.pointwise w.length v {locations w} isCompact_singleton hs ε he] with k hk
    exact hk _ (mem_singleton _)

end PhaseChoice
