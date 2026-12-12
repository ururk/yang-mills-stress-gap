import TrainMoment

/-! Moments of D(j+1) − q D(j) from unselected trains.
Each cluster has one of four separations. The mesh and physical-volume
limits in the public law precede the limit of large train spacing. -/
noncomputable section
namespace PhaseChoice.Ratio

open YangMills YangMills.Wilson YangMills.Wilson.ObservablePhases
open WilsonPair Filter MeasureTheory
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {T : Hierarchy C} {lattice : WilsonData B C}

def rdiff (T : Hierarchy C) (q : ℝ) (i : T.Character) (j : ℕ) : ℝ :=
  D T (density T) i (j+1) - q * D T (density T) i j

def coeff (q : ℝ) (d : Fin 4) : ℂ :=
  if d = 0 then -q else if d = 1 then 1 + 2 * q else if d = 2 then -2 - q else 1

def trainMoment (lattice : WilsonData B C) (T : Hierarchy C) (v : C.Token)
    (q : ℝ) (j k n : ℕ) : ℝ :=
  (∑ d : Fin k → Fin 4, (∏ a, coeff q (d a)) * read T none
    (train lattice (fun a => pairWord v (j + (d a).val)) (fun _ => false) n)).re

private def summand (T : Hierarchy C) (q : ℝ) (j : ℕ) {k : ℕ} (d : Fin k → Fin 4)
    (i : T.Character) : ℂ :=
  (∏ a, coeff q (d a)) * ∏ a, sample T (some i) (density T) (j + (d a).val)

private theorem expand (P : Reconstruction.Phases T) (q : ℝ) (j k : ℕ) (i : T.Character) :
    ((rdiff T q i j : ℝ) : ℂ)^k = ∑ d : Fin k → Fin 4, summand T q j d i := by
  have hd (m : ℕ) : ((D T (density T) i m : ℝ) : ℂ) = diff (sample T (some i) (density T)) m :=
    Complex.ext rfl (phase_diff_real P i m).symm
  have he : ((rdiff T q i j : ℝ) : ℂ) =
      ∑ t : Fin 4, coeff q t * sample T (some i) (density T) (j + t.val) := by
    rw [rdiff, Complex.ofReal_sub, Complex.ofReal_mul, hd, hd]
    simp [Fin.sum_univ_four, coeff, diff, Nat.add_assoc]
    ring
  rw [he, Fintype.sum_pow]
  simp only [Finset.prod_mul_distrib, summand]

private theorem product_cont (hr : T.Reconstructed) (j : ℕ) {k : ℕ}
    (d : Fin k → Fin 4) :
    Continuous (fun i => ∏ a, sample T (some i) (density T) (j + (d a).val)) :=
  continuous_finsetProd _ (fun _ _ => cont hr _ _)

private theorem sum_integral (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (q : ℝ) (j k : ℕ) :
    ((∫ i, (rdiff T q i j)^k ∂T.phaseMeasure : ℝ) : ℂ) =
      ∑ d : Fin k → Fin 4, ∫ i, summand T q j d i ∂T.phaseMeasure := by
  have := hr.normalized
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, expand P]
  exact integral_finsetSum _ fun d _ =>
    (continuous_const.mul (product_cont hr j d)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem train_term (law : ObservablePhases.Law lattice T)
    {v : C.Token} (hv : T.project v = density T) (q : ℝ) (j : ℕ) {k : ℕ} (d : Fin k → Fin 4) :
    Tendsto (fun n => (∏ a, coeff q (d a)) * read T none
      (train lattice (fun a => pairWord v (j + (d a).val)) (fun _ => false) n))
      atTop (𝓝 (∫ i, summand T q j d i ∂T.phaseMeasure)) := by
  have h := law.trains k (fun a => pairWord v (j + (d a).val)) (fun _ => false)
  simp only [Bool.false_eq_true, if_false, pairWord_signature, hv] at h
  unfold summand
  rw [integral_const_mul]
  exact h.const_mul _

/-- The real phase moment is obtained by a limit of unselected readings
on the same continuum hierarchy. The case k = 0 uses the empty train. -/
theorem train_moment (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (law : ObservablePhases.Law lattice T) {v : C.Token} (hv : T.project v = WilsonPair.density T)
    (q : ℝ) (j k : ℕ) : Tendsto (trainMoment lattice T v q j k) atTop
      (𝓝 (∫ i, (rdiff T q i j)^k ∂T.phaseMeasure)) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin 4))
    (fun d _ => train_term law hv q j d)
  rw [← sum_integral hr P] at h
  exact (Complex.continuous_re.tendsto _).comp h

/-- Each cluster lies in its own half-open time interval of length n. -/
theorem train_nodes (lattice : WilsonData B C) (v : C.Token) (j : ℕ)
    {k : ℕ} (d : Fin k → Fin 4) {n : ℕ} (hn : j+4 < n) :
    let w := train lattice (fun a => pairWord v (j + (d a).val)) (fun _ => false) n
    (w.map Prod.fst).Nodup ∧ ∀ x ∈ w, ∀ a, ∃ q : ℕ, x.1 a = (q : ℝ) := by
  intro w
  let p (r : Fin k) (t : Fin 2) : Spacetime :=
    WilsonPair.pair (j + (d r).val) t + EuclideanSpace.single timeAxis ((r.val : ℝ) * n)
  have hw : w.map Prod.fst = (List.ofFn fun r => List.ofFn (p r)).flatten := by
    unfold w train
    rw [List.map_flatten, List.map_ofFn]
    rfl
  have hp (r : Fin k) (t : Fin 2) (a : Axis) :
      p r t a = ((WilsonPair.coordinate (j + (d r).val) t a +
        (if a = timeAxis then r.val * n else 0) : ℕ) : ℝ) := by
    simp [p, WilsonPair.pair]
  constructor
  · rw [hw, List.nodup_flatten, List.forall_mem_ofFn_iff, List.pairwise_ofFn]
    constructor
    · intro r
      apply List.nodup_ofFn_ofInjective
      intro t u he
      exact (show Function.Injective (WilsonPair.pair (j + (d r).val)).ofLp from
        WilsonPair.separated_pair _) (add_right_cancel he)
    · intro r s hrs
      rw [List.disjoint_left]
      intro x hx hy
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨u, he⟩ := List.mem_ofFn.mp hy
      have eq := congrArg (fun y : Spacetime => y timeAxis) he
      simp only [hp, if_true, Nat.cast_inj] at eq
      have hlt : WilsonPair.coordinate (j + (d r).val) t timeAxis < n := by
        unfold WilsonPair.coordinate
        split <;> omega
      have hstep := Nat.mul_le_mul_right n (show r.val + 1 ≤ s.val from hrs)
      rw [Nat.add_mul, one_mul] at hstep
      omega
  · intro x hx a
    have h : x.1 ∈ w.map Prod.fst := List.mem_map_of_mem hx
    rw [hw] at h
    obtain ⟨l, hl, hx'⟩ := List.mem_flatten.mp h
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨t, he⟩ := List.mem_ofFn.mp hx'
    rw [← he]
    exact ⟨_, hp r t a⟩

end PhaseChoice.Ratio
