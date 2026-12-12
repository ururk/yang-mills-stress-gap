import TrainLimit
import RatioMoment
import LittleO
import TrainSites

/-! The finite test only uses the Wilson family, one token and a volume sequence.
First refine the mesh, then enlarge the period, then separate the clusters. -/
noncomputable section
namespace PhaseChoice.Ratio
open YangMills YangMills.Wilson YangMills.Wilson.ObservablePhases
open Filter MeasureTheory WilsonPair
open scoped Topology
variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

def cells (v : C.Token) (j : ℕ) {k : ℕ} (d : Fin k → Fin 4) (n : ℕ) : Word C :=
  (List.ofFn fun a : Fin k =>
    let z : Spacetime := EuclideanSpace.single timeAxis ((a.val : ℝ) * (n : ℝ))
    (pairWord v (j + (d a).val)).val.map fun p => (p.1 + z,p.2)).flatten

def finiteMoment (C : WilsonFamily g) (v : C.Token) (q : ℝ) (j k n p N : ℕ) : ℝ :=
  (∑ d : Fin k → Fin 4, (∏ a, coeff q (d a)) * finiteRead C (cells v j d n) p N).re

def finiteShift (C : WilsonFamily g) (v : C.Token) (q : ℝ) (j : ℕ) (k n p N : ℕ) : ℝ :=
  shift 1 k (fun l => finiteMoment C v q j l n p N)

theorem finite_moment_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (v : C.Token) (q : ℝ) (j k : ℕ)
    {n : ℕ} (hn : j+4 < n) :
    Tendsto (fun x : ℕ × ℕ => finiteMoment C v q j k n (o x.1) x.2) (atTop.curry atTop)
      (𝓝 (trainMoment lattice T v q j k n)) := by
  have ht (d : Fin k → Fin 4) :
      Tendsto (fun x : ℕ × ℕ => finiteRead C (cells v j d n) (o x.1) x.2)
        (atTop.curry atTop) (𝓝 (read T none (cells v j d n))) := by
    obtain ⟨hw,hq⟩ := train_nodes lattice v j d hn
    obtain ⟨r,hr,hs⟩ := ordered_read hf ho hc (cells v j d n) hw hq
    exact iterated (f := fun l N => finiteRead C (cells v j d n) (o l) N) hs hr
  have hs := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin 4))
    (fun d _ => (ht d).const_mul (∏ a, coeff q (d a)))
  exact (Complex.continuous_re.tendsto _).comp hs

lemma continuous_diff (hr : T.Reconstructed) (q : ℝ) (j : ℕ) :
    Continuous (fun i => rdiff T q i j) :=
  (contD hr _ _).sub (continuous_const.mul (contD hr _ _))

theorem train_shift (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (law : ObservablePhases.Law lattice T) {v : C.Token} (hv : T.project v = density T)
    (q : ℝ) (j k : ℕ) :
    Tendsto (fun n => shift 1 k (fun l => trainMoment lattice T v q j l n)) atTop
      (𝓝 (∫ i, (1 - rdiff T q i j)^k ∂T.phaseMeasure)) := by
  let := hr.normalized
  rw [← shift_integral T.phaseMeasure (continuous_diff hr q j)]
  exact shift_limit (train_moment hr P law hv q j) 1 k

/-- The filter order is essential. The mesh cutoff may depend on both
the volume and the spacing, and the volume cutoff may depend on the spacing. -/
theorem finite_shift_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    {v : C.Token} (hv : T.project v = density T) (q : ℝ) (j k : ℕ) :
    Tendsto (fun x : ℕ × ℕ × ℕ => finiteShift C v q j k x.1 (o x.2.1) x.2.2)
      (atTop.curry (atTop.curry atTop))
      (𝓝 (∫ i, (1 - rdiff T q i j)^k ∂T.phaseMeasure)) := by
  refine iterated (f := fun n (x : ℕ × ℕ) => finiteShift C v q j k n (o x.1) x.2)
    (train_shift hc.reconstruction P hc.phaseCorrelations hv q j k) ?_
  filter_upwards [eventually_gt_atTop (j+4)] with n hn
  exact shift_limit (fun l => finite_moment_limit hf ho hc v q j l hn) 1 k

/-- One rational q will work at unbounded separations. The test threshold
is a fixed number, independent of j, the degree, and all lattice cutoffs. -/
def Pass (C : WilsonFamily g) (o : ℕ → ℕ) (v : C.Token) (q : ℝ) (j : ℕ) : Prop :=
  ∃ k : ℕ, Odd k ∧ ∃ᶠ n : ℕ in atTop, ∃ᶠ l : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    2 ≤ finiteShift C v q j k n (o l) N

theorem pass_ratio (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {q : ℝ} {j : ℕ} (ht : Pass C o v q j) : ∃ i, rdiff T q i j < 0 := by
  let := hc.reconstruction.normalized
  let := hc.reconstruction.fullSupport
  obtain ⟨P⟩ := hc.vacuumSectors
  obtain ⟨k,hk,h⟩ := ht
  apply (odd_minimum T.phaseMeasure (continuous_diff hc.reconstruction q j) 0).mpr
  refine ⟨1,k,hk,lt_of_lt_of_le (b := (2:ℝ)) (by simp)
    (ge_of_tendsto_of_frequently (finite_shift_limit hf ho hc P hv q j k) ?_)⟩
  simp only [frequently_curry_iff]
  exact h

end PhaseChoice.Ratio
