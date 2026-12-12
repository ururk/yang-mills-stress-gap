import ClusterBase
import ClusterSlope

/-! Monotonicity of the corrected pressure on a finite window.
The change of the geometric correction in one direction covers the
possible loss allowed by the lower bound on the trace defect. -/
noncomputable section
namespace Cluster
open Pressure MeasureTheory

private theorem axis_volume {x y : Box} {i : Fin 4} (he : Along x y i) :
    (y i : ℝ) * vol x = (x i : ℝ) * vol y := by
  have hprod : (∏ j ∈ Finset.univ.erase i, (x j:ℝ)) =
      ∏ j ∈ Finset.univ.erase i, (y j:ℝ) :=
    Finset.prod_congr rfl fun j hj => congrArg Nat.cast (he j (Finset.mem_erase.mp hj).1)
  unfold vol
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => (y j:ℝ)) (Finset.mem_univ i), hprod,
    mul_left_comm]

private theorem pad_gain {x y : Box} {i : Fin 4} {q : ℝ} {b : ℕ}
    (hq : 0 < q) (hu : q ≤ 1/2) (he : Along x y i) (hi : x i < y i)
    (hy : y ≤ cube (2*b)) : q^(2*b) ≤ pad q x - pad q y := by
  have hq1 : q ≤ 1 := hu.trans (by norm_num)
  have hsum : pad q x - pad q y = q^(x i) - q^(y i) := by
    rw [pad, pad, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hj
      rw [he j hj, sub_self]
    · simp
  rw [hsum]
  have h := pow_le_pow_of_le_one hq.le hq1 (show x i + 1 ≤ y i from hi)
  rw [pow_succ] at h
  apply (pow_le_pow_of_le_one hq.le hq1 (show y i ≤ 2*b from hy i)).trans
  linarith only [h, mul_le_mul_of_nonneg_left hu (pow_nonneg hq.le (x i))]

variable {g : YangMills.GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] (β : ℝ) (d k : ℕ+) {q : ℝ} {b : ℕ}

private theorem along_mono (hq : 0 < q) (hu : q ≤ 1/2)
    (hf : Floor (Rect.logZ μ β d) k b (q^(2*b))) {x y : Box} {i : Fin 4}
    (hx : cube 2 ≤ x) (h : x ≤ y) (hy : y ≤ cube (2*b)) (he : Along x y i) :
    corrected (Rect.logZ μ β d) k q y ≤ corrected (Rect.logZ μ β d) k q x := by
  rcases (h i).eq_or_lt with hi|hi
  · have hxy : x = y := funext fun j => by
      by_cases hj : j = i
      · exact hj.symm ▸ hi
      exact he j hj
    rw [hxy]
  let f := Rect.logZ μ β d
  let c := Real.log (k.val:ℝ)
  have hv : 1 ≤ vol x :=
    (by norm_num [vol,cube] : 1 ≤ vol (cube 2)).trans (vol_mono hx)
  have hxi : 0 < (y i:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hi)
  have hdiff : 0 ≤ (y i:ℝ) - x i := sub_nonneg.mpr (Nat.cast_le.mpr (h i))
  have hstep : (f y - c) * x i - (f x - c) * y i ≤
      q^(2*b)*((y i:ℝ) - x i) := by
    have hs := slope μ β d hx h he
    have hg := hf y (hx.trans h) hy i
    unfold gap at hg
    unfold f c
    linarith only [hs, mul_le_mul_of_nonneg_right hg hdiff]
  have hpress : (f y - c) / vol y - (f x - c) / vol x ≤ q^(2*b) := by
    have cancel (a u v : ℝ) (hp : 0 < v) : a / v * (u * v) = a*u := by field_simp
    apply le_of_mul_le_mul_right _ (mul_pos hxi (vol_pos hx))
    rw [sub_mul, cancel _ _ _ (vol_pos hx), axis_volume he, cancel _ _ _ (vol_pos (hx.trans h))]
    apply hstep.trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
    rw [← axis_volume he]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (le_mul_of_one_le_right hxi.le hv)
  apply mul_le_mul_of_nonneg_left _ (factor_pos k).le
  change (f y - c) / vol y + pad q y ≤ (f x - c) / vol x + pad q x
  linarith only [hpress, pad_gain hq hu he hi hy]

theorem mono (hq : 0 < q) (hu : q ≤ 1/2)
    (hf : Floor (Rect.logZ μ β d) k b (q^(2*b))) {x y : Box}
    (hx : cube 2 ≤ x) (h : x ≤ y) (hy : y ≤ cube (2*b)) :
    corrected (Rect.logZ μ β d) k q y ≤ corrected (Rect.logZ μ β d) k q x := by
  let p := corrected (Rect.logZ μ β d) k q
  let mix (s : Finset (Fin 4)) : Box := fun j => if j ∈ s then y j else x j
  have lo (s) : cube 2 ≤ mix s := by
    intro i
    unfold mix
    split
    · exact (hx.trans h) i
    exact hx i
  have up (s) : mix s ≤ cube (2*b) := by
    intro i
    unfold mix
    split
    · exact hy i
    exact (h.trans hy) i
  have claim (s) : p (mix s) ≤ p x := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have he : Along (mix s) (mix (insert i s)) i := by
        intro j hj
        simp [mix,hj]
      have hm : mix s ≤ mix (insert i s) := by
        intro j
        by_cases hj : j = i
        · simpa [mix,hj,hi] using h i
        exact (he j hj).le
      exact (along_mono μ β d k hq hu hf (lo s) hm (up _) he).trans ih
  simpa [mix,p] using claim Finset.univ

end Cluster
