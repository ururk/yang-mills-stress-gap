import SliceOdds
import SliceTerminal
import SliceScalar

/-! Mutual information is a sum of nonnegative contributions from
revealing coordinates in any order, including in blocks. -/
noncomputable section
namespace Slice
open MeasureTheory Finset

variable {I X : Type}

/-- An increasing sequence of revealed coordinates. -/
structure Reveal (S : Finset I) where
  count : ℕ
  seen : ℕ → Finset I
  start : seen 0 = ∅
  last : seen count = S
  step : ∀ i, seen i ⊆ seen (i+1)

variable {S : Finset I}

theorem within (A : Reveal S) {i : ℕ} (hi : i ≤ A.count) : A.seen i ⊆ S := by
  have hm : Monotone A.seen := monotone_nat_of_le_succ A.step
  exact (hm hi).trans_eq A.last

theorem telescope (f : ℕ → ℕ → ℝ) (m n : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n,
      ((f (i+1) (j+1) - f (i+1) j) - (f i (j+1) - f i j))) =
        f m n - f m 0 - f 0 n + f 0 0 := by
  have e := sum_range_sub (fun i => f i n - f i 0) m
  refine Eq.trans ?_ (e.trans (by ring))
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_sub_distrib, sum_range_sub (f (i+1)), sum_range_sub (f i)]

variable [Fintype I] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def increment (p : Pair I X → ℝ) (A B : Reveal S) (i j : ℕ) :=
  odds μ p (A.seen i) (B.seen j) (A.seen (i+1)) (B.seen (j+1))

def cell (p : Pair I X → ℝ) (A B : Reveal S) (i j : ℕ) :=
  ∫ z, p z * Real.log (increment μ p A B i j z) ∂law I μ

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [BorelSpace X] {p : Pair I X → ℝ}

theorem cell_bound [DecidableEq I] (hc : Continuous p) (hp : ∀ z, 0 < p z)
    (A B : Reveal S) (i j : ℕ) :
    0 ≤ cell μ p A B i j ∧
    cell μ p A B i j ≤ energy (law I μ) p (increment μ p A B i j) :=
  quadratic _ hc hp (odds_cont μ hc hp _ _ _ _) (odds_pos μ hc hp _ _ _ _)
    (inverse_norm μ hc hp (A.step i) (B.step j))

variable {v : (I → X) → (I → X) → ℝ}

theorem pointwise (hv : State (Measure.pi (fun _ : I => μ)) v)
    (A B : Reveal S)
    (hloc : ∀ x x' y y', (∀ e ∈ S, x e = x' e) → (∀ e ∈ S, y e = y' e) →
      v x y = v x' y') (z : Pair I X) :
    contrast (Measure.pi (fun _ : I => μ)) v z =
      ∑ i ∈ range A.count, ∑ j ∈ range B.count,
        Real.log (increment μ (joint v) A B i j z) := by
  let f (i j : ℕ) := Real.log (pin μ (joint v) (A.seen i) (B.seen j) z)
  have hp (s t : Finset I) := pin_pos μ (joint_cont hv) (joint_pos hv) s t z
  have he (i j : ℕ) : Real.log (increment μ (joint v) A B i j z) =
      (f (i+1) (j+1) - f (i+1) j) - (f i (j+1) - f i j) := by
    unfold increment odds f
    rw [Real.log_div (mul_pos (hp _ _) (hp _ _)).ne' (mul_pos (hp _ _) (hp _ _)).ne',
      Real.log_mul (hp _ _).ne' (hp _ _).ne',Real.log_mul (hp _ _).ne' (hp _ _).ne']
    ring
  simp_rw [he]
  rw [telescope]
  simp only [f,A.start,B.start,A.last,B.last]
  exact (terminal μ hv S hloc z).symm

theorem chain (hv : State (Measure.pi (fun _ : I => μ)) v)
    (A B : Reveal S)
    (hloc : ∀ x x' y y', (∀ e ∈ S, x e = x' e) → (∀ e ∈ S, y e = y' e) →
      v x y = v x' y') :
    info (Measure.pi (fun _ : I => μ)) v =
      ∑ i ∈ range A.count, ∑ j ∈ range B.count, cell μ (joint v) A B i j := by
  have hi (i j : ℕ) : Integrable
      (fun z => joint v z * Real.log (increment μ (joint v) A B i j z)) (law I μ) :=
    compact_int ((joint_cont hv).mul ((odds_cont μ (joint_cont hv) (joint_pos hv) _ _ _ _).log
      (fun z => (odds_pos μ (joint_cont hv) (joint_pos hv) _ _ _ _ z).ne')))
  unfold info cell
  simp_rw [pointwise μ hv A B hloc, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j

end Slice
