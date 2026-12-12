import ClusterBase

/-! A correction decaying geometrically with each axis length. Its
doubling cost is itself bounded by the square of the previous cost. -/
noncomputable section
namespace Cluster
open Pressure

def bump (q : ℝ) (x : Box) (i : Fin 4) := 2 * vol x * (q^(x i) - (q^(x i))^2)

theorem pad_change (q : ℝ) (x : Box) (i : Fin 4) :
    pad q x - pad q (doubleAt x i) = q^(x i) - (q^(x i))^2 := by
  unfold pad
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [doubleAt, mul_comm 2, pow_mul]
  · intro j _ hj
    simp [doubleAt,hj]
  · simp

theorem corrected_drop (f : Box → ℝ) (k : ℕ+) (q : ℝ) {x : Box} (hx : cube 2 ≤ x) (i : Fin 4) :
    dropAt (corrected f k q) x i = factor k * (gap f k x i + bump q x i) := by
  have hv := vol_pos hx
  unfold dropAt corrected
  rw [← mul_sub, add_sub_add_comm, pad_change,vol_double]
  unfold gap bump
  field_simp
  ring

theorem vol_lower {x : Box} (hx : cube 2 ≤ x) : 16 ≤ vol x :=
  le_trans (show 16 ≤ vol (cube 2) by norm_num [vol,cube]) (vol_mono hx)

private theorem scalar_bump {v u : ℝ} (hv : 16 ≤ v) (hu : 0 ≤ u) (ht : u ≤ 1/2) :
    2*u ≤ 2*v*(u-u^2) ∧ 2*(2*v)*(u^2-(u^2)^2) ≤ (2*v*(u-u^2))^2 := by
  have h₁ : v*u ≤ 2*v*(u-u^2) := by
    linarith only [mul_le_mul_of_nonneg_left ht
      (mul_nonneg (show 0 ≤ v by linarith) hu)]
  have h₂ : 2*u ≤ v*u := mul_le_mul_of_nonneg_right (by linarith) hu
  refine ⟨h₂.trans h₁,?_⟩
  have ha := mul_le_mul_of_nonneg_right (show 4 ≤ v by linarith)
    (show 0 ≤ v*u^2 from mul_nonneg (by linarith) (sq_nonneg u))
  linarith only [ha, pow_le_pow_left₀ (mul_nonneg (show 0 ≤ v by linarith) hu) h₁ 2,
    mul_nonneg (show 0 ≤ v by linarith) (sq_nonneg (u^2))]

theorem bump_bounds {b : ℕ} {q : ℝ} (hq : 0 < q) (hu : q ≤ 1/2)
    {x : Box} (hx : cube 2 ≤ x) (hy : x ≤ cube (2*b)) (i : Fin 4) :
    2*q^(2*b) ≤ bump q x i ∧ bump q (doubleAt x i) i ≤ (bump q x i)^2 := by
  have h1 : q ≤ 1 := by linarith
  have hi := (show 2 ≤ x i from hx i)
  have hq' : q^(x i) ≤ 1/2 :=
    (pow_le_of_le_one hq.le h1 (show x i ≠ 0 by omega)).trans hu
  obtain ⟨hl,h⟩ := scalar_bump (vol_lower hx) (pow_nonneg hq.le _) hq'
  refine ⟨le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hq.le h1 (show x i ≤ 2*b from hy i)) (by norm_num)) hl,?_⟩
  unfold bump
  rw [vol_double,show doubleAt x i i = x i * 2 by simp [doubleAt,mul_comm],pow_mul]
  exact h

theorem cost_control {a e t : ℝ} (he : 0 < e) (ha : 2*e ≤ a) (ht : -e ≤ t) :
    |t| ≤ t+a ∧ a^2 ≤ 4*(t+a)^2 := by
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,?_⟩
  have h := pow_le_pow_left₀ (show 0 ≤ a by linarith) (show a ≤ 2*(t+a) by linarith) 2
  linarith only [h]

end Cluster
