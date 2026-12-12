import RectBridge
import ClusterPower

/-! Compare the doubling loss at a larger period with the change in
normalized log partition along one axis. The finite estimate uses the
tangent inequality for the logarithm on normalized power weights. -/

noncomputable section
namespace Cluster
open Pressure MeasureTheory Filter Thermal
open scoped Topology WilsonCut

section
variable {ι : Type} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
include hx

private theorem tangent {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hN : 0 < ∑ i, x i ^ n) (hK : 0 < ∑ i, x i ^ k) :
    ((k:ℝ) - n) * (∑ i, x i ^ n * Real.log (x i)) +
      (Real.log (∑ i, x i ^ n) - Real.log (∑ i, x i ^ k)) * (∑ i, x i ^ n) ≤ 0 := by
  let N := ∑ i, x i ^ n
  let K := ∑ i, x i ^ k
  change 0 < N at hN
  change 0 < K at hK
  have he (i : ι) :
      ((k:ℝ) - n) * (x i ^ n * Real.log (x i)) +
        (Real.log N - Real.log K) * x i ^ n ≤ (N/K) * x i ^ k - x i ^ n := by
    rcases (hx i).eq_or_lt with h|h
    · simp [← h, zero_pow hn.ne', zero_pow hk.ne']
    have hq := Real.log_le_sub_one_of_pos
      (show 0 < ((N/K)*x i^k)/(x i^n) by positivity)
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_div hN.ne' hK.ne',
      Real.log_pow, Real.log_pow] at hq
    have hb := mul_le_mul_of_nonneg_right hq (pow_pos h n).le
    rw [sub_mul _ 1, div_mul_cancel₀ _ (pow_pos h n).ne', one_mul] at hb
    linarith only [hb]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  exact hsum.trans_eq (show N / K * K - N = 0 by rw [div_mul_cancel₀ _ hK.ne', sub_self])

private theorem finite_slope {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hM : 0 < ∑ i, x i ^ m) (hN : 0 < ∑ i, x i ^ n) (hD : 0 < ∑ i, x i ^ (2*n)) :
    (2 * Real.log (∑ i, x i ^ n) - Real.log (∑ i, x i ^ (2*n))) * ((n:ℝ) - m) ≤
      Real.log (∑ i, x i ^ m) * n - Real.log (∑ i, x i ^ n) * m := by
  have hn := hm.trans_le hmn
  have h1 := tangent x hx hn hm hN hM
  have h2 := tangent x hx hn (by omega : 0 < 2*n) hN hD
  push_cast at h2
  have hn' : 0 ≤ (n:ℝ) - m := sub_nonneg.mpr (by exact_mod_cast hmn)
  apply le_of_mul_le_mul_right _ hN
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_left h2 hn']

end

theorem axis_slope {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {K : Kernel X} (hp : Positive K)
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hM : 0 < partition μ K m)
    (hN : 0 < partition μ K n) (hD : 0 < partition μ K (2*n)) :
    (2 * Real.log (partition μ K n) - Real.log (partition μ K (2*n))) * ((n:ℝ) - m) ≤
      Real.log (partition μ K m) * n - Real.log (partition μ K n) * m := by
  obtain ⟨G,a,ha,ht⟩ := power_limit μ hp
  have h1 := ht m hm
  have h2 := ht n (hm.trans_le hmn)
  have h3 := ht (2*n) (by omega)
  have hl := (((h2.log hN.ne').const_mul 2).sub (h3.log hD.ne')).mul_const ((n:ℝ) - m)
  have hr := ((h1.log hM.ne').mul_const (n:ℝ)).sub ((h2.log hN.ne').mul_const (m:ℝ))
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [h1.eventually (lt_mem_nhds hM), h2.eventually (lt_mem_nhds hN),
    h3.eventually (lt_mem_nhds hD)] with j hj hk hl'
  exact finite_slope (a j) (ha j) hm hmn hj hk hl'

theorem slope {g : YangMills.GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] (β : ℝ) (d : ℕ+) {x y : Box} {i : Fin 4}
    (hx : cube 2 ≤ x) (hxy : x ≤ y) (he : Along x y i) :
    let f := Rect.logZ μ β d
    (2*f y - f (doubleAt y i)) * ((y i:ℝ) - x i) ≤ f x * (y i:ℝ) - f y * (x i:ℝ) := by
  have ex := Rect.represent μ β d hx (le_refl x) (i:=i) (fun _ _ => rfl)
  have ey := Rect.represent μ β d hx hxy he
  have ez := Rect.represent μ β d hx (hxy.trans (grow y i)) (i:=i)
    (fun j hj => (he j hj).trans (along_double y i j hj))
  rw [show doubleAt y i i = 2 * y i by simp [doubleAt]] at ez
  have hM := Rect.positive μ β (Rect.sizes d x)
  have hN := Rect.positive μ β (Rect.sizes d y)
  have hD := Rect.positive μ β (Rect.sizes d (doubleAt y i))
  dsimp only [Rect.logZ]
  rw [ex] at hM ⊢
  rw [ey] at hN ⊢
  rw [ez] at hD ⊢
  exact axis_slope _ (Rect.axis_pos μ β d _)
    (lt_of_lt_of_le (by decide : 0 < 2) (hx i)) (hxy i) hM hN hD

end Cluster
