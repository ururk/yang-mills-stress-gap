import TrainMoment

/-! The trains used for phase moments lie on integer Euclidean time sites.
The spacing bound places both points of cluster r in [r*n, (r+1)*n). -/
noncomputable section
namespace PhaseChoice

open YangMills YangMills.Wilson YangMills.Wilson.ObservablePhases

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

theorem train_nodes (lattice : WilsonData B C) (v : C.Token) (j : ℕ)
    {k : ℕ} (d : Fin k → Fin 3) {n : ℕ} (hn : j+3 < n) :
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

end PhaseChoice
