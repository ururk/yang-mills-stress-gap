import Mathlib

/-! Count intervals of bounded width among the first n doublings.
A logarithmic upper envelope gives a positive lower density of them. -/
noncomputable section
namespace Flow
open Filter Real Finset

def size (j : ℕ) : ℕ := 2^(j+1)

lemma size_ge (j : ℕ) : 2 ≤ size j := by
  unfold size
  exact le_self_pow₀ (by decide : 1 ≤ (2:ℕ)) (by omega)

lemma size_next (j : ℕ) : size (j+1) = 2 * size j := by
  unfold size
  rw [pow_succ, mul_comm]

lemma growing : Tendsto size atTop atTop := by
  apply StrictMono.tendsto_atTop
  exact strictMono_nat_of_lt_succ fun j => by rw [size_next]; have := size_ge j; omega

def Envelope (b : ℕ → ℝ) (s : ℝ) : Prop :=
  ∀ c : ℝ, s < c → ∀ᶠ t : ℕ in atTop, b t < c * log t

theorem dyadic {b : ℕ → ℝ} {s c : ℝ} (h : Envelope b s)
    (hc : s * log 2 < c) :
    ∀ᶠ n : ℕ in atTop, b (size n) < c*n := by
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  obtain ⟨r,hr,hrc⟩ := exists_between (show s < c / log 2 from (lt_div_iff₀ hl).mpr hc)
  have hh := sub_pos.mpr ((lt_div_iff₀ hl).mp hrc)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [growing.eventually (h r hr),
    (ht.const_mul_atTop hh).eventually (eventually_gt_atTop (r*log 2))] with n hn he
  apply hn.trans
  unfold size
  rw [Nat.cast_pow,Nat.cast_ofNat, log_pow,Nat.cast_add,Nat.cast_one]
  linarith

/-- A gap of width a or more can occur on at most c/a of the steps. -/
theorem frequency {x : ℕ → ℝ} {c a : ℝ} (hx : 0 < x 0) (hi : StrictMono x)
    (ha : 0 < a) (he : ∀ᶠ n : ℕ in atTop, x n < c*n)
    (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ j, x (j+1) - x j < a → P j) :
    ∀ᶠ n : ℕ in atTop, (1 - c/a) * n < (((range n).filter P).card:ℝ) := by
  filter_upwards [he] with n hn
  have hsum : (∑ j ∈ range n, (a - if P j then a else 0)) ≤ x n - x 0 := by
    rw [← sum_range_sub x]
    apply sum_le_sum
    intro j _
    split_ifs with hj
    · simpa using (sub_nonneg.mpr (hi (Nat.lt_succ_self j)).le)
    · rw [sub_zero]
      exact le_of_not_gt (fun hu => hj (hp j hu))
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_range] at hsum
  apply lt_of_mul_lt_mul_right _ ha.le
  rw [mul_right_comm,sub_mul,one_mul,div_mul_cancel₀ _ ha.ne']
  linarith

end Flow
