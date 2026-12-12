import TrainLimit
import TrainNodes
import TrainSites

/-! The finite test only uses the Wilson family, one token and a volume sequence.
First refine the mesh, then enlarge the period, then separate the clusters. -/
noncomputable section
namespace PhaseChoice
open YangMills YangMills.Wilson YangMills.Wilson.ObservablePhases
open Filter MeasureTheory WilsonPair
open scoped Topology
variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

def cells (v : C.Token) (j : ℕ) {k : ℕ} (d : Fin k → Fin 3) (n : ℕ) : Word C :=
  (List.ofFn fun a : Fin k =>
    let z : Spacetime := EuclideanSpace.single timeAxis ((a.val : ℝ) * (n : ℝ))
    (pairWord v (j + (d a).val)).val.map fun p => (p.1 + z,p.2)).flatten

def finiteMoment (C : WilsonFamily g) (v : C.Token) (j k n p N : ℕ) : ℝ :=
  (∑ d : Fin k → Fin 3, (∏ a, coeff (d a)) * finiteRead C (cells v j d n) p N).re

def finiteShift (C : WilsonFamily g) (v : C.Token) (j : ℕ) (b : ℝ) (k n p N : ℕ) : ℝ :=
  shift b k (fun l => finiteMoment C v j l n p N)

theorem finite_moment_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (v : C.Token) (j k : ℕ)
    {n : ℕ} (hn : j+3 < n) :
    Tendsto (fun x : ℕ × ℕ => finiteMoment C v j k n (o x.1) x.2) (atTop.curry atTop)
      (𝓝 (trainMoment lattice T v j k n)) := by
  have ht (d : Fin k → Fin 3) :
      Tendsto (fun x : ℕ × ℕ => finiteRead C (cells v j d n) (o x.1) x.2)
        (atTop.curry atTop) (𝓝 (read T none (cells v j d n))) := by
    obtain ⟨hw,hq⟩ := train_nodes lattice v j d hn
    obtain ⟨r,hr,hs⟩ := ordered_read hf ho hc (cells v j d n) hw hq
    exact iterated (f := fun l N => finiteRead C (cells v j d n) (o l) N) hs hr
  have hs := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin 3))
    (fun d _ => (ht d).const_mul (∏ a, coeff (d a)))
  exact (Complex.continuous_re.tendsto _).comp hs

/-- The filter order is essential. The mesh cutoff may depend on both
the volume and the spacing, and the volume cutoff may depend on the spacing. -/
theorem finite_shift_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    {v : C.Token} (hv : T.project v = density T) (j : ℕ) (b : ℝ) (k : ℕ) :
    Tendsto (fun x : ℕ × ℕ × ℕ => finiteShift C v j b k x.1 (o x.2.1) x.2.2)
      (atTop.curry (atTop.curry atTop))
      (𝓝 (∫ i, (b - D T (density T) i j)^k ∂T.phaseMeasure)) := by
  refine iterated (f := fun n (x : ℕ × ℕ) => finiteShift C v j b k n (o x.1) x.2)
    (train_shift hc.reconstruction P hc.phaseCorrelations hv j b k) ?_
  filter_upwards [eventually_gt_atTop (j+3)] with n hn
  exact shift_limit (fun l => finite_moment_limit hf ho hc v j l hn) b k

/-- The strict threshold is witnessed at arbitrarily large spacings,
period indices and mesh indices. The auxiliary real number c keeps a strict
margin when taking limits. -/
def Below (C : WilsonFamily g) (o : ℕ → ℕ) (v : C.Token) (j : ℕ) (a : ℝ) : Prop :=
  ∃ (b : ℝ) (k : ℕ) (c : ℝ), Odd k ∧ (b-a)^k < c ∧
    ∃ᶠ n : ℕ in atTop, ∃ᶠ l : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      c ≤ finiteShift C v j b k n (o l) N

theorem below_iff (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    (j : ℕ) (a : ℝ) :
    Below C o v j a ↔ ∃ i, D T (density T) i j < a := by
  let := hc.reconstruction.normalized
  let := hc.reconstruction.fullSupport
  obtain ⟨P⟩ := hc.vacuumSectors
  rw [odd_minimum T.phaseMeasure (contD hc.reconstruction _ j) a]
  constructor
  · rintro ⟨b,k,c,hk,hc',h⟩
    refine ⟨b,k,hk,hc'.trans_le (ge_of_tendsto_of_frequently
      (finite_shift_limit hf ho hc P hv j b k) ?_)⟩
    simp only [frequently_curry_iff]
    exact h
  rintro ⟨b,k,hk,h⟩
  obtain ⟨c,hc',hcc⟩ := exists_between h
  refine ⟨b,k,c,hk,hc',?_⟩
  have hh := (finite_shift_limit hf ho hc P hv j b k).eventually (lt_mem_nhds hcc)
  simp only [eventually_curry_iff] at hh
  exact hh.frequently.mono fun n hn => hn.frequently.mono fun l hl =>
    hl.frequently.mono fun N hN => le_of_lt hN

end PhaseChoice
