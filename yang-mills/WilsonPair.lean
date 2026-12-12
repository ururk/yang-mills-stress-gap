import Mathlib
import YangMills.Existence

/-!
Evaluate one physical field pair on the Wilson lattice. Time separations are j+1
in physical units. First refine the mesh, then increase the physical period.
-/
noncomputable section
namespace WilsonPair
open YangMills YangMills.Wilson
open MeasureTheory Filter Set
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

def coordinate (j : ℕ) (i : Fin 2) (a : Axis) : ℕ :=
  if i = 1 ∧ a = timeAxis then j + 1 else 0

def pair (j : ℕ) : Points 2 :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun a => (coordinate j i a : ℝ)

def sites (C : WilsonFamily g) (j N p : ℕ) : Fin 2 → Site (C.period p * C.denominator N) :=
  fun i a => (↑(coordinate j i a * (C.denominator N).val) : ZMod _)

lemma separated_pair (j : ℕ) : pair j ∈ separated 2 := by
  have hne : (pair j) 0 ≠ (pair j) 1 := by
    intro eq
    have h := congrArg time eq
    change (coordinate j 0 timeAxis : ℝ) = (coordinate j 1 timeAxis : ℝ) at h
    simp [coordinate] at h
    linarith
  change Function.Injective (pair j).ofLp
  intro i k h
  fin_cases i <;> fin_cases k
  · rfl
  · exact (hne h).elim
  · exact (hne h.symm).elim
  · rfl

lemma small {p j : ℕ} (h : 2 * (j + 1) < (C.period p).val) (i : Fin 2) (a : Axis) :
    2 * coordinate j i a < (C.period p).val := by
  unfold coordinate
  split <;> omega

lemma inside {p j : ℕ} (h : 2 * (j + 1) < (C.period p).val) :
    pair j ∈ periodPatch C p 2 := by
  refine ⟨separated_pair j, fun i a => ?_⟩
  change -((C.period p).val / (2 : ℝ)) < (coordinate j i a : ℝ) ∧
    (coordinate j i a : ℝ) < (C.period p).val / (2 : ℝ)
  have hh : 2 * (coordinate j i a : ℝ) < ((C.period p).val : ℝ) := by
    exact_mod_cast small h i a
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (coordinate j i a)]

lemma exact_node {p j : ℕ} (h : 2 * (j + 1) < (C.period p).val) (N : ℕ) :
    nodePosition C N p (sites C j N p) = pair j := by
  ext i a
  have hd : 0 < (C.denominator N).val := (C.denominator N).property
  have hv : coordinate j i a * (C.denominator N).val ≤
      (C.period p * C.denominator N).val / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    change _ ≤ (C.period p).val * (C.denominator N).val
    rw [mul_right_comm, mul_comm (coordinate _ _ _) 2]
    exact Nat.mul_le_mul_right _ (small h i a).le
  change ((C.denominator N).val : ℝ)⁻¹ * ((ZMod.valMinAbs
    (↑(coordinate j i a * (C.denominator N).val) : ZMod (C.period p * C.denominator N).val)) : ℝ)
      = (coordinate j i a : ℝ)
  rw [ZMod.valMinAbs_natCast_of_le_half hv]
  push_cast
  have hn : ((C.denominator N).val : ℝ) ≠ 0 := by positivity
  field_simp

/-- A finite, unselected, uncentered product with identical tokens. -/
def raw (C : WilsonFamily g) (v : C.Token) (j p N : ℕ) : ℂ :=
  C.finiteMoment N p (fun _ : Fin 2 => v) (sites C j N p)

def sample (T : Hierarchy C) (s : Option T.Character) (u : T.Tag) (j : ℕ) : ℂ :=
  T.correlation s (fun _ : Fin 2 => u) (pair j)

def Ordered (f : ℕ → ℕ → ℂ) (z : ℂ) : Prop :=
  ∃ row : ℕ → ℂ, (∀ᶠ k in atTop, Tendsto (f k) atTop (𝓝 (row k))) ∧
    Tendsto row atTop (𝓝 z)

theorem point (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (v : C.Token) (j : ℕ) :
    Ordered (fun k => raw C v j (o k)) (sample T none (T.project v) j) := by
  let w : Fin 2 → C.Token := fun _ => v
  have hs : {pair j} ⊆ (separated 2 : Set (Points 2)) := singleton_subset_iff.mpr (separated_pair j)
  refine ⟨fun k => periodValue values (o k) w (pair j), ?_, ?_⟩
  · have ht := (C.periodStrict.comp ho).tendsto_atTop
    filter_upwards [ht.eventually (eventually_gt_atTop (2 * (j + 1)))] with k hk
    exact Metric.tendsto_nhds.mpr <| by
      intro ε he
      obtain ⟨δ, hd, hev⟩ := hf.fixedPeriod (o k) 2 w {pair j} isCompact_singleton
        (singleton_subset_iff.mpr (inside hk)) ε he
      filter_upwards [hev] with N hn
      exact hn _ (mem_singleton _) (sites C j N (o k)) (by rw [exact_node hk, dist_self]; exact hd)
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hc.pointwise 2 w {pair j} isCompact_singleton hs ε he] with k hk
    exact hk _ (mem_singleton _)

def diff (f : ℕ → ℂ) (j : ℕ) := (f j - f (j+1)) - (f (j+1) - f (j+2))

theorem Ordered.sub {f g : ℕ → ℕ → ℂ} {a b : ℂ} (h : Ordered f a) (k : Ordered g b) :
    Ordered (fun i N => f i N - g i N) (a - b) := by
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨y, hy, hy'⟩ := k
  refine ⟨fun i => x i - y i, ?_, hx'.sub hy'⟩
  filter_upwards [hx, hy] with i hi hj
  exact hi.sub hj

theorem stress_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (a b : Axis) :
    ∃ v : C.Token, T.project v = ⟨4, T.stress a b⟩ ∧ ∀ j : ℕ,
      Ordered (fun k N => diff (fun n => raw C v n (o k) N) j)
        (diff (sample T none ⟨4, T.stress a b⟩) j) := by
  obtain ⟨v, hv⟩ := hc.reconstruction.represents ⟨4, T.stress a b⟩
  refine ⟨v, hv, ?_⟩
  intro j
  rw [← hv]
  have h := point hf ho hc v
  exact ((h j).sub (h (j+1))).sub ((h (j+1)).sub (h (j+2)))

end WilsonPair
