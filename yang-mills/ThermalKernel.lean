import ThermalLoop
import ThermalGram

/-! A comparison of unmarked partition functions at three temporal lengths
suffices for marked decay, without a bound on the matrix dimension or on
the multiplicity of the leading transfer eigenvalue. -/
noncomputable section
namespace Thermal
open MeasureTheory Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)

def partition (K : Kernel X) (H : ℕ) := loop μ id (emptyWord K H)

def Test (K : Kernel X) (H : ℕ) (q : ℝ) : Prop :=
  0 < partition μ K H ∧ 0 < partition μ K (H*2) ∧
  partition μ K H * partition μ K (H*3) <
    (1+(q^H)^4) * (partition μ K (H*2))^2

variable [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    [IsProbabilityMeasure μ]

theorem kernel_bound {K M : Kernel X} (hK : Positive K) (hM : Symmetric M)
    {H n : ℕ} (hn : 1 ≤ n) (h : 2*(n+2) ≤ H) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (ht : Test μ K H q) :
    curvature (fun j => loop μ id (pairWord K M H j)) n ≤
      2 * q^(n-1) * loop μ id (pairWord K M H 1) +
        q^H * (loop μ id (fourWord K M H) + partition μ K H) := by
  obtain ⟨G, hG⟩ := grids X
  have hl := loop_limit μ (fun k => (G k).approx) (fun k => (G k).approx_measurable) hG
  have z := hl (emptyWord K H)
  have y := hl (emptyWord K (H*2))
  have u := hl (emptyWord K (H*3))
  have a (j : ℕ) := hl (pairWord K M H j)
  have b := hl (fourWord K M H)
  have test := (z.mul u).eventually_lt
    ((y.pow 2).const_mul (1+(q^H)^4)) ht.2.2
  apply le_of_tendsto_of_tendsto
    (((a n).sub (a (n+1))).sub ((a (n+1)).sub (a (n+2))))
    (((a 1).const_mul (2*q^(n-1))).add ((b.add z).const_mul (q^H)))
  filter_upwards [z.eventually (lt_mem_nhds ht.1),y.eventually (lt_mem_nhds ht.2.1),test]
    with k hz hy hqk
  exact (G k).comparison μ hK hM hn h hq hq' hz hy hqk.le

/-- Only the actual time separations present in the interior need to be
realized by the measured strip. No coincident pair enters the bound. -/
structure Represents (K M : Kernel X) (H : ℕ) (A : ℕ → ℝ) (B : ℝ) : Prop where
  positive : Positive K
  symmetric : Symmetric M
  pair (j : ℕ) : 1 ≤ j → j < H →
    loop μ id (pairWord K M H j) = partition μ K H * A j
  fourth : loop μ id (fourWord K M H) = partition μ K H * B

theorem normalized {K M : Kernel X} {A : ℕ → ℝ} {B : ℝ}
    {H n : ℕ} (hr : Represents μ K M H A B) (hn : 1 ≤ n) (h : 2*(n+2) ≤ H)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (ht : Test μ K H q) :
    curvature A n ≤ 2 * q^(n-1) * A 1 + q^H * (B+1) := by
  have hu := kernel_bound μ hr.positive hr.symmetric hn h hq hq' ht
  unfold curvature at hu ⊢
  dsimp only at hu
  rw [hr.pair n hn (by omega), hr.pair (n+1) (by omega) (by omega),
    hr.pair (n+2) (by omega) (by omega), hr.pair 1 le_rfl (by omega),hr.fourth] at hu
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [hu]

end Thermal
