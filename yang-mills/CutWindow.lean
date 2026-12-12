import Mathlib

/-! A polynomial bound for even lattice separations before the midpoint
of a finite reflection-symmetric time circle. -/

namespace WilsonCut

def delta (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  (A n - A (n+2)) - (A (n+2) - A (n+4))

/-- Even-site slopes are nondecreasing by midpoint convexity. The reflected
slope has opposite sign, so the earlier slope is nonpositive. -/
theorem half_window {H : ℕ} (A : ℕ → ℝ)
    (hs : ∀ a, 1 ≤ a → a < H → A (2*a) = A (2*(H-a)))
    (hc : ∀ a b, 1 ≤ a → a < H → 1 ≤ b → b < H →
      0 ≤ A (2*a) + A (2*b) - 2 * A (a+b))
    {n : ℕ} (hn : 1 ≤ n) (hnH : 2*(n+1) ≤ H) : A (2*(n+1)) ≤ A (2*n) := by
  have slope (m : ℕ) (hm : n ≤ m) (hmH : m+1 < H) :
      A (2*(n+1)) - A (2*n) ≤ A (2*(m+1)) - A (2*m) := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have h := hc m (m+2) (by omega) (by omega) (by omega) (by omega)
      rw [show m + (m+2) = 2*(m+1) by omega] at h
      change _ ≤ A (2*(m+2)) - A (2*(m+1))
      linarith only [ih (by omega), h]
  have h := slope (H-(n+1)) (by omega) (by omega)
  rw [show H-(n+1)+1 = H-n by omega, ← hs n hn (by omega),
      ← hs (n+1) (by omega) (by omega)] at h
  linarith only [h]

/-- Weighted telescoping with both endpoint terms retained. -/
theorem even_tail_bound {H : ℕ} (A : ℕ → ℝ)
    (hd : ∀ a, 1 ≤ a → 2*(a+1) ≤ H-2 → delta A (2*(a+1)) ≤ delta A (2*a))
    {n : ℕ} (hn : 1 ≤ n) (hnH : 2*(n+2) ≤ H) :
    (n : ℝ) * (n+1) / 2 * delta A (2*n) +
      n * (A (2*n+2) - A (2*n+4)) + A (2*n+2) ≤ A 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [delta]
  | succ n hn ih =>
    have h := mul_le_mul_of_nonneg_left (hd n hn (by omega))
      (show 0 ≤ (n : ℝ) * (n+1) / 2 by positivity)
    have hprev := ih (by omega)
    push_cast
    calc
      _ = (n : ℝ) * (n+1) / 2 * delta A (2*(n+1)) +
          n * (A (2*n+2) - A (2*n+4)) + A (2*n+2) := by
        unfold delta
        rw [show 2*(n+1) = 2*n+2 by omega, show 2*n+2+2 = 2*n+4 by omega]
        ring
      _ ≤ _ := by linarith only [h, hprev]

theorem finite_even_bound {H : ℕ} (A : ℕ → ℝ)
    (ha : ∀ a, 1 ≤ a → a < H → 0 ≤ A (2*a))
    (hs : ∀ a, 1 ≤ a → a < H → A (2*a) = A (2*(H-a)))
    (hc : ∀ a b, 1 ≤ a → a < H → 1 ≤ b → b < H →
      0 ≤ A (2*a) + A (2*b) - 2 * A (a+b))
    (hd : ∀ a, 1 ≤ a → 2*(a+1) ≤ H-2 → delta A (2*(a+1)) ≤ delta A (2*a))
    {n : ℕ} (hn : 1 ≤ n) (hnH : 2*(n+2) ≤ H) :
    (n : ℝ) * (n+1) / 2 * delta A (2*n) ≤ A 2 := by
  have hm := half_window A hs hc (n := n+1) (by omega) hnH
  have hp := ha (n+1) (by omega) (by omega)
  rw [show 2*(n+1+1) = 2*n+4 by omega, show 2*(n+1) = 2*n+2 by omega] at hm
  rw [show 2*(n+1) = 2*n+2 by omega] at hp
  exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hm))).trans
    ((le_add_of_nonneg_right hp).trans (even_tail_bound A hd hn hnH))

end WilsonCut
