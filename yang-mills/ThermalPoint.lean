import Mathlib

/-! A bound for the contribution of two nonnegative transfer eigenvalues.
The larger eigenvalue may carry either exponent in the original product. -/

namespace Thermal

private lemma ratio_error {H : ℕ} {r a s : ℝ}
    (hH : H ≠ 0) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 < s) :
    (1-r)^2 ≤ |a^H / s - 1| + |(r*a)^H / s - 1| := by
  have h₁ : r^H * (a^H / s - 1) ≤ |a^H / s - 1| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg hr H)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr hr'))
  calc
    _ ≤ 1-r := pow_le_of_le_one (sub_nonneg.mpr hr') (sub_le_self 1 hr) two_ne_zero
    _ ≤ 1-r^H := sub_le_sub_left (pow_le_of_le_one hr hr' hH) _
    _ = r^H * (a^H / s - 1) + -((r*a)^H / s - 1) := by
      rw [mul_pow]
      field_simp
      ring
    _ ≤ _ := add_le_add h₁ (neg_le_abs _)

/-- Put the larger eigenvalue first. Its size can be zero, so obtain the
ratio as a witness before using it in the estimates. -/
private lemma ordered {H i j k : ℕ} {q s a b : ℝ}
    (hH : H ≠ 0) (he : i+j+2 = H-2) (hj : k ≤ j)
    (hq : 0 < q) (hq' : q ≤ 1) (hs : 0 < s)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    q^H * (a^i * b^j * (a-b)^2) ≤
      q^H * q^k * (a^(H-2) + b^(H-2)) +
      (a^(H-2) * |a^H / s - 1| + b^(H-2) * |b^H / s - 1|) := by
  have ha := hb.trans hba
  obtain ⟨r, hr, hr', hbr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ b = r*a := by
    rcases ha.eq_or_lt with h|h
    · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; linarith⟩
    exact ⟨b / a, div_nonneg hb h.le, (div_le_one h).mpr hba,
      (div_mul_cancel₀ b h.ne').symm⟩
  subst b
  have hsplit : a^i * (r*a)^j * (a-r*a)^2 = a^(H-2) * (r^j * (1-r)^2) := by
    rw [show a-r*a = a*(1-r) by ring, mul_pow, mul_pow, ← he, pow_add, pow_add]
    ring
  rw [hsplit]
  rcases le_total r q with h|h
  · have hsmall : r^j * (1-r)^2 ≤ q^k :=
      (mul_le_of_le_one_right (pow_nonneg hr j)
        (pow_le_one₀ (sub_nonneg.mpr hr') (sub_le_self 1 hr))).trans
        ((pow_le_pow_left₀ hr h j).trans (pow_le_pow_of_le_one hq.le hq' hj))
    calc
      _ ≤ q^H * (a^(H-2) * q^k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall (by positivity))
          (by positivity)
      _ = q^H * q^k * a^(H-2) := by ring
      _ ≤ q^H * q^k * (a^(H-2) + (r*a)^(H-2)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hlarge : r^j * (1-r)^2 ≤ |a^H / s - 1| + |(r*a)^H / s - 1| :=
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr hr')).trans
        (ratio_error hH hr hr' hs)
    have hleft : q^H * a^(H-2) ≤ a^(H-2) :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ hq.le hq')
    have hright : q^H * a^(H-2) ≤ (r*a)^(H-2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one hq.le hq' (Nat.sub_le H 2)).trans
          (pow_le_pow_left₀ hq.le h _)) (by positivity)
    calc
      _ ≤ q^H * (a^(H-2) * (|a^H / s - 1| + |(r*a)^H / s - 1|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlarge (by positivity))
          (by positivity)
      _ ≤ a^(H-2) * |a^H / s - 1| + (r*a)^(H-2) * |(r*a)^H / s - 1| := by
        rw [← mul_assoc, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hleft (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hright (abs_nonneg _))
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem point {H n : ℕ} {q s a b : ℝ}
    (hn : 1 ≤ n) (h : 2*(n+2) ≤ H) (hq : 0 < q) (hq' : q ≤ 1) (hs : 0 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q^H * (a^(H-n-3) * b^(n-1) * (a-b)^2) ≤
      q^H * q^(n-1) * (a^(H-2) + b^(H-2)) +
      (a^(H-2) * |a^H / s - 1| + b^(H-2) * |b^H / s - 1|) := by
  rcases le_total b a with hba|hab
  · exact ordered (by omega) (by omega) le_rfl hq hq' hs hb hba
  rw [mul_comm (a^(H-n-3)) (b^(n-1)), show (a-b)^2 = (b-a)^2 by ring,
    add_comm (a^(H-2)) (b^(H-2)),
    add_comm (a^(H-2) * |a^H / s - 1|) (b^(H-2) * |b^H / s - 1|)]
  exact ordered (by omega) (by omega) (by omega) hq hq' hs ha hab

end Thermal
