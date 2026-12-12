import Mathlib

/-!
Weighted variance and a row estimate for a finite transfer spectrum.
The square completion uses only nonnegative powers of each eigenvalue,
so it also applies to zero eigenvalues at the endpoint H = 4.
-/

namespace Thermal

theorem variance {ι : Type*} [Fintype ι] (x : ι → ℝ) {Z Y U : ℝ}
    (hz : 0 < Z) (hy : 0 < Y) (eZ : ∑ i, x i = Z)
    (eY : ∑ i, (x i)^2 = Y) (eU : ∑ i, (x i)^3 = U) :
    ∑ i, x i * (x i / (Y/Z) - 1)^2 = Z * (U * Z / Y^2 - 1) := by
  have expand (v : ℝ) : v * (v / (Y/Z) - 1)^2 =
      v^3 * (Y/Z)⁻¹ ^ 2 - v^2 * (2 * (Y/Z)⁻¹) + v := by
    rw [div_eq_mul_inv v]
    ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, eZ, eY, eU]
  field_simp
  ring

private lemma young {H : ℕ} (hH : 4 ≤ H) {a : ℝ} (ha : 0 ≤ a) (w t d : ℝ) :
    t * (2 * (w * (a^(H-2) * |d|))) ≤
      t^2 * (w^2 * a^(H-4)) + a^H * d^2 := by
  have e2 : a^(H-2) = a^(H-4) * a^2 := by rw [← pow_add, show H-4+2 = H-2 by omega]
  have e4 : a^H = a^(H-4) * a^4 := by rw [← pow_add, show H-4+4 = H by omega]
  rw [e2, e4, ← sq_abs d]
  linarith only [mul_nonneg (pow_nonneg ha (H-4)) (sq_nonneg (t*w - a^2*|d|))]

theorem rows {ι : Type*} [Fintype ι] (a W : ι → ℝ) {H : ℕ} (hH : 4 ≤ H)
    (ha : ∀ i, 0 ≤ a i) {q : ℝ} (hq : 0 < q) {Z Y U : ℝ}
    (hz : 0 < Z) (hy : 0 < Y) (eZ : ∑ i, (a i)^H = Z)
    (eY : ∑ i, ((a i)^H)^2 = Y) (eU : ∑ i, ((a i)^H)^3 = U)
    (h : Z*U ≤ (1+(q^H)^4)*Y^2) :
    2 * (∑ i, W i * ((a i)^(H-2) * |(a i)^H / (Y/Z) - 1|)) ≤
      (q^H)^2 * ((∑ i, (W i)^2 * (a i)^(H-4)) + Z) := by
  let t := (q^H)^2
  have ht : 0 < t := by unfold t; positivity
  have bound : (∑ i, (a i)^H * ((a i)^H / (Y/Z) - 1)^2) ≤ Z * t^2 := by
    rw [variance (fun i => (a i)^H) hz hy eZ eY eU]
    apply mul_le_mul_of_nonneg_left _ hz.le
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < Y^2)]
    unfold t
    linarith only [h]
  apply le_of_mul_le_mul_left _ ht
  calc
    _ ≤ t^2 * (∑ i, (W i)^2 * (a i)^(H-4)) +
        (∑ i, (a i)^H * ((a i)^H / (Y/Z) - 1)^2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => young hH (ha i) (W i) t ((a i)^H / (Y/Z) - 1)
    _ ≤ t^2 * (∑ i, (W i)^2 * (a i)^(H-4)) + Z * t^2 := add_le_add_right bound _
    _ = _ := by unfold t; ring

end Thermal
