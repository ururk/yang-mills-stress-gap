import ClusterPower
import ClusterMoment

/-! Rescale a finite nonnegative spectrum to total mass k. Homogeneity
removes the normalization before passing to the quadrature limit, so even
the zero transfer needs no division by its partition function. -/

noncomputable section
namespace Cluster
open MeasureTheory Filter Thermal
open scoped Topology

private theorem homogeneous {ι : Type} [Fintype ι]
    (k : ℕ+) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let z := ∑ i, x i
    let y := ∑ i, (x i)^2
    let w := ∑ i, (x i)^4
    y^2 - (k.val:ℝ)*w ≤ 2*(k.val:ℝ)*((k.val:ℝ)+1)^4*(z^2/(k.val:ℝ)-y)^2 := by
  intro z y w
  have hk : 0 < (k.val:ℝ) := Nat.cast_pos.mpr k.property
  have hz : 0 ≤ z := Finset.sum_nonneg fun i _ => hx i
  rcases hz.eq_or_lt with h0 | hp
  · have he (i : ι) : x i = 0 :=
      le_antisymm ((Finset.single_le_sum (f := x) (fun j _ => hx j)
        (Finset.mem_univ i)).trans_eq h0.symm) (hx i)
    simp [y,w,z,he]
  let b := (k.val:ℝ)/z
  have hb : 0 < b := div_pos hk hp
  have hn : ∑ i, b*x i = (k.val:ℝ) := by
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hp.ne'
  have hm := moment k (fun i => b*x i) (fun i => mul_nonneg hb.le (hx i)) hn
  have hs : (∑ i, (b*x i)^2) = b^2*y := by simp only [mul_pow,y,Finset.mul_sum]
  have hr : (∑ i, (b*x i)^4) = b^4*w := by simp only [mul_pow,w,Finset.mul_sum]
  have hd : b^2*(z^2/(k.val:ℝ)-y) = (k.val:ℝ)-b^2*y := by
    unfold b
    field_simp
  apply le_of_mul_le_mul_left _ (pow_pos hb 4)
  calc
    _ = (∑ i, (b*x i)^2)^2 - (k.val:ℝ)*(∑ i, (b*x i)^4) := by rw [hs,hr]; ring
    _ ≤ 2*(k.val:ℝ)*((k.val:ℝ)+1)^4*((k.val:ℝ) - ∑ i, (b*x i)^2)^2 := hm
    _ = _ := by rw [hs,← hd]; ring

theorem trace {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ+) {K : Thermal.Kernel X}
    (hK : Thermal.Positive K) {n : ℕ} (hn : 0 < n) :
    let z := Thermal.partition μ K n
    let y := Thermal.partition μ K (2*n)
    let w := Thermal.partition μ K (4*n)
    y^2 - (k.val:ℝ)*w ≤ 2*(k.val:ℝ)*((k.val:ℝ)+1)^4*(z^2/(k.val:ℝ)-y)^2 := by
  obtain ⟨G,a,ha,ht⟩ := power_limit μ hK
  have z := ht n hn
  have y := ht (2*n) (by omega)
  have w := ht (4*n) (by omega)
  apply le_of_tendsto_of_tendsto ((y.pow 2).sub (w.const_mul (k.val:ℝ)))
    (((((z.pow 2).div_const (k.val:ℝ)).sub y).pow 2).const_mul
      (2*(k.val:ℝ)*((k.val:ℝ)+1)^4))
  refine Eventually.of_forall fun j => ?_
  have h := homogeneous k (fun i => a j i ^ n) (fun i => pow_nonneg (ha j i) _)
  simpa only [← pow_mul, show n*2 = 2*n by omega, show n*4 = 4*n by omega] using h

end Cluster
