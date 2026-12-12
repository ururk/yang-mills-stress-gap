import ClusterBase
import ClusterSlope

/-! Along a fixed transfer direction the logarithmic doubling gap is
nonincreasing. It suffices to check its lower bound at the final length
for each transverse box. -/
noncomputable section
namespace Cluster
open Pressure MeasureTheory Filter Thermal
open scoped Topology WilsonCut

section
variable {ι : Type} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
include hx

private theorem shifted {m n : ℕ} (h : m ≤ n) (t : ℕ) :
    (∑ i, x i^n) * (∑ i, x i^(m+t)) ≤ (∑ i, x i^m) * (∑ i, x i^(n+t)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have hs (a b c e : ℝ) (h : a*b + b*a ≤ c*e + e*c) : a*b ≤ c*e := by
    linarith only [h]
  apply hs
  simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hp : 0 ≤ (x i^d - x j^d) * (x i^t - x j^t) := by
    rcases le_total (x i) (x j) with he|he
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (hx i) he d))
        (sub_nonpos.mpr (pow_le_pow_left₀ (hx i) he t))
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hx j) he d))
      (sub_nonneg.mpr (pow_le_pow_left₀ (hx j) he t))
  simp only [pow_add]
  linarith only [mul_nonneg (mul_nonneg (pow_nonneg (hx i) m) (pow_nonneg (hx j) m)) hp]

private theorem power_ratio {m n : ℕ} (h : m ≤ n) :
    (∑ i, x i^n)^2 * (∑ i, x i^(2*m)) ≤ (∑ i, x i^m)^2 * (∑ i, x i^(2*n)) := by
  have h1 := shifted x hx h m
  have h2 := shifted x hx h n
  rw [Nat.add_comm n m] at h1
  rw [two_mul,two_mul]
  have hp (a : ℕ) : 0 ≤ ∑ i, x i^a :=
    Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _
  linarith only [mul_le_mul_of_nonneg_left h1 (hp n),mul_le_mul_of_nonneg_left h2 (hp m)]

end

private theorem axis_ratio {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {K : Kernel X} (hp : Positive K)
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (partition μ K n)^2 * partition μ K (2*m) ≤
      (partition μ K m)^2 * partition μ K (2*n) := by
  obtain ⟨G,a,ha,ht⟩ := power_limit μ hp
  have h1 := ((ht n (by omega)).pow 2).mul (ht (2*m) (by omega))
  have h2 := ((ht m hm).pow 2).mul (ht (2*n) (by omega))
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun j => power_ratio (a j) (ha j) hmn)

variable {g : YangMills.GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] (β : ℝ) (d k : ℕ+) {x y : Box} {i : Fin 4}

theorem gap_mono (hx : cube 2 ≤ x) (h : x ≤ y) (he : Along x y i) :
    gap (Rect.logZ μ β d) k y i ≤ gap (Rect.logZ μ β d) k x i := by
  have ex := Rect.represent μ β d hx (le_refl x) (i:=i) (fun _ _ => rfl)
  have ey := Rect.represent μ β d hx h he
  have ex' := Rect.represent μ β d hx (grow x i) (along_double x i)
  have ey' := Rect.represent μ β d hx (h.trans (grow y i)) (i:=i)
    (fun j hj => (he j hj).trans (along_double y i j hj))
  rw [show doubleAt x i i = 2 * x i by simp [doubleAt]] at ex'
  rw [show doubleAt y i i = 2 * y i by simp [doubleAt]] at ey'
  let Z := fun z => Rect.normalizer μ (Rect.sizes d z) β
  have hZ (z : Box) : 0 < Z z := Rect.positive μ β _
  have hr : Z y ^ 2 * Z (doubleAt x i) ≤ Z x ^ 2 * Z (doubleAt y i) := by
    unfold Z
    rw [ex,ey,ex',ey']
    exact axis_ratio _ (Rect.axis_pos μ β d _)
      (lt_of_lt_of_le (by decide : 0 < 2) (hx i)) (h i)
  have hl := Real.log_le_log (mul_pos (pow_pos (hZ _) 2) (hZ _)) hr
  rw [Real.log_mul (pow_pos (hZ _) 2).ne' (hZ _).ne',
    Real.log_mul (pow_pos (hZ _) 2).ne' (hZ _).ne', Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  unfold gap Rect.logZ
  unfold Z at hl
  linarith only [hl]

theorem at_end {b : ℕ} {ε : ℝ}
    (h : ∀ x : Box, cube 2 ≤ x → x ≤ cube (2*b) → ∀ i : Fin 4,
      x i = 2*b → -ε ≤ gap (Rect.logZ μ β d) k x i) :
    Floor (Rect.logZ μ β d) k b ε := by
  intro x hx hu i
  let y := Function.update x i (2*b)
  have he : Along x y i := by
    intro j hj
    simp [y,hj]
  have hy : y i = 2*b := by simp [y]
  have hxy : x ≤ y := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [hy]
      exact hu i
    exact (he j hj).le
  have hub : y ≤ cube (2*b) := by
    intro j
    by_cases hj : j = i
    · subst j
      exact hy.le
    exact (he j hj).symm.le.trans (hu j)
  exact (h y (hx.trans hxy) hub i hy).trans (gap_mono μ β d k hx hxy he)

end Cluster
