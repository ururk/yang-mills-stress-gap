import SliceChain
import SliceCross

/-! The quadratic test allows different error budgets in each pair of
steps. A step can reveal a single link, or a whole block of them. -/
noncomputable section
namespace Slice
open MeasureTheory Finset

variable {I X : Type} [Fintype I] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {S : Finset I} (p : Pair I X → ℝ) (A B : Reveal S)

def bill :=
  ∑ i ∈ range A.count, ∑ j ∈ range B.count, energy (law I μ) p (increment μ p A B i j)

def Controlled (d : ℕ → ℕ → ℝ) : Prop :=
  ∀ i < A.count, ∀ j < B.count, Cross μ p (A.seen i) (B.seen j)
    (A.seen (i+1)) (B.seen (j+1)) (d i j)

variable [DecidableEq I] [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [BorelSpace X] {p : Pair I X → ℝ}

theorem bill_cap (hc : Continuous p) (hp : ∀ z, 0 < p z) (hn : (∫ z, p z ∂law I μ) = 1)
    {d : ℕ → ℕ → ℝ} (hb : Controlled μ p A B d) :
    bill μ p A B ≤ 2 * ∑ i ∈ range A.count, ∑ j ∈ range B.count, (d i j)^2 := by
  unfold bill
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  exact energy_cap _ hc hp (odds_cont μ hc hp _ _ _ _) (odds_pos μ hc hp _ _ _ _)
    (inverse_norm μ hc hp (A.step i) (B.step j)) hn
    (log_odds μ hc hp (A.step i) (B.step j) (hb i (mem_range.mp hi) j (mem_range.mp hj)))

theorem info_cap {v : (I → X) → (I → X) → ℝ}
    (hv : State (Measure.pi (fun _ : I => μ)) v)
    (hloc : ∀ x x' y y', (∀ e ∈ S, x e = x' e) → (∀ e ∈ S, y e = y' e) →
      v x y = v x' y') :
    info (Measure.pi (fun _ : I => μ)) v ≤ bill μ (joint v) A B := by
  rw [chain μ hv A B hloc]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    (cell_bound μ (joint_cont hv) (joint_pos hv) A B i j).2

theorem uniform_cap (hc : Continuous p) (hp : ∀ z, 0 < p z) (hn : (∫ z, p z ∂law I μ) = 1)
    {n : ℕ} (ha : A.count = n) (hb : B.count = n)
    (hu : Controlled μ p A B (fun _ _ => 1 / (250 * (n:ℝ)))) :
    bill μ p A B ≤ 1/30000 := by
  apply (bill_cap μ A B hc hp hn hu).trans
  simp only [ha,hb,sum_const,card_range,nsmul_eq_mul]
  by_cases hn' : n = 0
  · rw [hn']
    norm_num
  have hx : (n:ℝ) ≠ 0 := by exact_mod_cast hn'
  field_simp
  norm_num

end Slice
