import Mathlib

/-! From a homogeneous fourth-moment inequality to a one-sided
estimate for the logarithmic pressure relative to log k. -/
noncomputable section
namespace Cluster

def coeff (k : ℕ+) : ℝ := 2 * (k.val:ℝ) * ((k.val:ℝ) + 1)^4

def factor (k : ℕ+) : ℝ := 16 * (coeff k + 1)

theorem coeff_pos (k : ℕ+) : 0 < coeff k := by
  unfold coeff
  have := k.property
  positivity

theorem factor_large (k : ℕ+) : 16 ≤ factor k := by
  unfold factor
  linarith only [coeff_pos k]

theorem factor_pos (k : ℕ+) : 0 < factor k :=
  lt_of_lt_of_le (by norm_num) (factor_large k)

private theorem first {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hu : a ≤ 1/2)
    (hl : |Real.log x| ≤ a) : (x-1)^2 ≤ 4*a^2 := by
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at he
  have ht := mul_le_mul_of_nonneg_right he hx.le
  rw [sub_mul, inv_mul_cancel₀ hx.ne', one_mul] at ht
  have hb : x-1 ≤ 2*a := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-a by linarith)
    linarith only [ht, mul_le_mul_of_nonneg_right (abs_le.mp hl).2 hx.le,
      mul_le_mul_of_nonneg_right hu ha]
  have hw : -(2*a) ≤ x-1 := by
    linarith only [ha,(abs_le.mp hl).1,Real.log_le_sub_one_of_pos hx]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hw)]

private theorem second {v C a : ℝ} (hv : 0 < v) (hc : 0 ≤ C)
    (ha : 0 ≤ a) (hu : 16*(C+1)*a ≤ 1/10) (hm : 1-v ≤ 4*C*a^2) :
    Real.log v⁻¹ ≤ 8*C*a^2 := by
  have hl : a ≤ 1/2 := by linarith only [hu,mul_nonneg hc ha]
  have hh : 1/2 ≤ v := by
    linarith only [hm,mul_le_mul_of_nonneg_right hu ha,hl,sq_nonneg a]
  apply (Real.log_le_sub_one_of_pos (inv_pos.mpr hv)).trans
  rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hv]
  linarith only [hm,mul_le_mul_of_nonneg_right hh (mul_nonneg hc (sq_nonneg a))]

theorem scalar (k : ℕ+) {z y u a : ℝ} (hz : 0 < z) (hy : 0 < y) (hu : 0 < u)
    (hm : y^2 - (k.val:ℝ)*u ≤ coeff k * (z^2/(k.val:ℝ) - y)^2)
    (hd : |2*Real.log z - Real.log y - Real.log (k.val:ℝ)| ≤ a)
    (ha : factor k * a ≤ 1/10) :
    2*Real.log y - Real.log u - Real.log (k.val:ℝ) ≤ 8 * coeff k * a^2 := by
  have hk : 0 < (k.val:ℝ) := Nat.cast_pos.mpr k.property
  have hc := (coeff_pos k).le
  have h0 := (abs_nonneg _).trans hd
  have hs : a ≤ 1/2 := by linarith only [ha,mul_le_mul_of_nonneg_right (factor_large k) h0]
  have hd' : |Real.log (z^2 / (k.val:ℝ) / y)| ≤ a := by
    rw [Real.log_div (by positivity) hy.ne', Real.log_div (by positivity) hk.ne',Real.log_pow,
      Nat.cast_ofNat, sub_right_comm]
    exact hd
  have hx := first (by positivity) h0 hs hd'
  have h : 1 - (k.val:ℝ)*u/y^2 ≤ 4*coeff k*a^2 := by
    calc
      _ ≤ coeff k * (z^2 / (k.val:ℝ) / y - 1)^2 := by
        apply le_of_mul_le_mul_right _ (pow_pos hy 2)
        convert! hm using 1 <;> field_simp
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hx hc]
  have he := second (by positivity) hc h0 ha h
  rw [Real.log_inv, Real.log_div (by positivity) (by positivity), Real.log_mul hk.ne' hu.ne',
    Real.log_pow, Nat.cast_ofNat] at he
  linarith only [he]

end Cluster
