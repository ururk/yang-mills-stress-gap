import CutWindow

/-! Bounds at every order of the two-step second difference. Each backward
summation increases the lower index of the binomial coefficient by one. -/

namespace WilsonCut

def tower (A : ℕ → ℝ) (r : ℕ) : ℕ → ℝ := (delta^[r]) A

theorem tower_succ (A : ℕ → ℝ) (r : ℕ) :
    tower A (r+1) = delta (tower A r) :=
  Function.iterate_succ_apply' delta r A

/-- Sum one finite sequence of differences backwards, keeping the nonnegative
boundary value. Pascal's identity accounts for the new leftmost summand. -/
private lemma accumulate (F : ℕ → ℝ) (n k : ℕ) (x : ℝ)
    (hb : 0 ≤ F (n+1))
    (h : ∀ a, 1 ≤ a → a ≤ n →
      (Nat.choose (n-a+k) k : ℝ) * x ≤ F a - F (a+1)) :
    ∀ a, 1 ≤ a → a ≤ n →
      (Nat.choose (n-a+(k+1)) (k+1) : ℝ) * x ≤ F a := by
  intro a ha han
  induction han using Nat.decreasingInduction with
  | self =>
    have hlast := h n ha le_rfl
    simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, one_mul] at hlast ⊢
    exact hlast.trans (sub_le_self _ hb)
  | of_succ a han ih =>
    have hnext := ih (by omega)
    rw [show n-(a+1)+(k+1) = n-a+k by omega] at hnext
    rw [← Nat.add_assoc, Nat.choose_succ_succ', Nat.cast_add, add_mul]
    linarith only [h a ha (by omega), hnext]

/-- The estimate can start at any even site between 2 and 2n. -/
theorem binomial_tail (A : ℕ → ℝ) (r n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j ≤ r, ∀ a, 1 ≤ a → a ≤ n+1 → 0 ≤ tower A j (2*a))
    (hd : ∀ j ≤ r, ∀ a, 1 ≤ a → a ≤ n+1 →
      tower A j (2*(a+1)) ≤ tower A j (2*a)) :
    ∀ a, 1 ≤ a → a ≤ n →
      (Nat.choose (n-a+2*r) (2*r) : ℝ) * tower A r (2*n) ≤ A (2*a) := by
  induction r generalizing A with
  | zero =>
    intro a ha han
    simp only [Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    induction han using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ a han ih => exact (ih (by omega)).trans (hd 0 le_rfl a ha (by omega))
  | succ r ih =>
    have h := ih (delta A)
      (fun j hj => hp (j+1) (by omega))
      (fun j hj => hd (j+1) (by omega))
    let F (a : ℕ) := A (2*a)
    let G (a : ℕ) := F a - F (a+1)
    let x := tower A (r+1) (2*n)
    have hG : 0 ≤ G (n+1) := sub_nonneg.mpr (hd 0 (by omega) (n+1) (by omega) le_rfl)
    have hF : 0 ≤ F (n+1) := hp 0 (by omega) (n+1) (by omega) le_rfl
    have hstep (a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) :
        (Nat.choose (n-a+2*r) (2*r) : ℝ) * x ≤ G a - G (a+1) := by
      unfold G F
      rw [show 2*(a+1+1) = 2*a+4 by omega, show 2*(a+1) = 2*a+2 by omega]
      exact h a ha han
    have hfirst := accumulate G n (2*r) x hG hstep
    rw [show 2*(r+1) = 2*r+1+1 by omega]
    exact accumulate F n (2*r+1) x hF hfirst

theorem binomial_window (A : ℕ → ℝ) (r n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j ≤ r, ∀ a, 1 ≤ a → a ≤ n+1 → 0 ≤ tower A j (2*a))
    (hd : ∀ j ≤ r, ∀ a, 1 ≤ a → a ≤ n+1 →
      tower A j (2*(a+1)) ≤ tower A j (2*a)) :
    (Nat.choose (n-1+2*r) (2*r) : ℝ) * tower A r (2*n) ≤ A 2 :=
  binomial_tail A r n hn hp hd 1 le_rfl hn

end WilsonCut
