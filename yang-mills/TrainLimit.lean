import OddMinimum
import TrainMoment

/-! Finite combinations of widely separated energy-density pairs.
Shift the random variable by b before taking an odd power. No estimate
of the probability of the minimizing set appears in this criterion. -/
noncomputable section
namespace PhaseChoice
open YangMills YangMills.Wilson Filter MeasureTheory WilsonPair
open scoped Topology

/-- A binomial combination of raw moments, including the empty word. -/
def shift (b : ℝ) (k : ℕ) (M : ℕ → ℝ) : ℝ :=
  ∑ l ∈ Finset.range (k+1), ((-1:ℝ)^l * b^(k-l) * k.choose l) * M l

theorem shift_integral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) (b : ℝ) (k : ℕ) :
    shift b k (fun l => ∫ x, (f x)^l ∂μ) = ∫ x, (b - f x)^k ∂μ := by
  let c := fun l : ℕ => (-1:ℝ)^l * b^(k-l) * k.choose l
  have h (x : X) : (b - f x)^k = ∑ l ∈ Finset.range (k+1), c l * (f x)^l := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← neg_one_mul (f x), mul_pow]
    unfold c
    ring
  simp_rw [h]
  have hi (l : ℕ) : Integrable (fun x => c l * (f x)^l) μ :=
    ((hf.pow l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul (c l)
  rw [integral_finsetSum _ (fun l _ => hi l)]
  simp only [integral_const_mul, shift, c]

theorem shift_limit {X : Type*} {L : Filter X} {M : ℕ → X → ℝ} {m : ℕ → ℝ}
    (h : ∀ l, Tendsto (M l) L (𝓝 (m l))) (b : ℝ) (k : ℕ) :
    Tendsto (fun x => shift b k (fun l => M l x)) L (𝓝 (shift b k m)) := by
  unfold shift
  exact tendsto_finsetSum _ fun l _ => (h l).const_mul _

/-- A curried filter preserves the order of the two limits. No uniformity in
the outer variable is needed, even when the inner limit only exists on a tail. -/
theorem iterated {X Y F : Type*} [PseudoMetricSpace F] {L : Filter X} {U : Filter Y}
    {f : X → Y → F} {w : X → F} {a : F}
    (hw : Tendsto w L (𝓝 a)) (hf : ∀ᶠ x in L, Tendsto (f x) U (𝓝 (w x))) :
    Tendsto (fun p : X × Y => f p.1 p.2) (L.curry U) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [eventually_curry_iff]
  filter_upwards [hf, Metric.tendsto_nhds.mp hw (ε/2) (half_pos hε)] with x hx hx'
  filter_upwards [Metric.tendsto_nhds.mp hx (ε/2) (half_pos hε)] with y hy
  exact (dist_triangle (f x y) (w x) a).trans_lt ((add_lt_add hy hx').trans_eq (add_halves ε))

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {T : Hierarchy C} {lattice : WilsonData B C}

theorem train_shift (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (law : ObservablePhases.Law lattice T) {v : C.Token} (hv : T.project v = density T)
    (j : ℕ) (b : ℝ) (k : ℕ) :
    Tendsto (fun n => shift b k (fun l => trainMoment lattice T v j l n)) atTop
      (𝓝 (∫ i, (b - D T (density T) i j)^k ∂T.phaseMeasure)) := by
  let := hr.normalized
  rw [← shift_integral T.phaseMeasure (contD hr _ j)]
  exact shift_limit (train_moment hr P law hv j) b k

end PhaseChoice
