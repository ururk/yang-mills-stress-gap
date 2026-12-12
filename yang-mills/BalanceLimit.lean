import Mathlib

/-! Geometric bounds on successive losses control the whole excess over
the limiting pressure. Subtracting a geometric tail gives a monotone sequence. -/
namespace Balance
open Filter
open scoped Topology

private theorem adjusted {P : ℕ → ℝ} {B q C : ℝ} (hB : 0 ≤ B) (hq : 0 < q)
    (hc : 1 ≤ C - C/q) (hs : ∀ n : ℕ, P n - P (n+1) ≤ B / q^n) :
    Monotone (fun n => P n - C * B / q^n) := by
  apply monotone_nat_of_le_succ
  intro n
  have h : B ≤ C*B - C*B/q := by
    calc
      _ ≤ (C-C/q)*B := le_mul_of_one_le_left hB hc
      _ = _ := by ring
  have he : C*B/q^n - C*B/q^(n+1) = (C*B - C*B/q)/q^n := by
    rw [pow_succ, mul_comm (q^n), ← div_div, sub_div]
  have hn := (hs n).trans (div_le_div_of_nonneg_right h (pow_nonneg hq.le n))
  rw [← he] at hn
  linarith only [hn]

private theorem tail_le {P : ℕ → ℝ} {q A L : ℝ} (hq : 1 < q)
    (ht : Tendsto P atTop (𝓝 L)) (hm : Monotone (fun n => P n - A / q^n)) (n : ℕ) :
    P n - L ≤ A / q^n := by
  have hz : Tendsto (fun k : ℕ => A / q^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hq)
  have he := hm.ge_of_tendsto (ht.sub hz) n
  linarith only [he]

theorem limit {P : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ n : ℕ, 0 ≤ P n - P (n+1) ∧ P n - P (n+1) ≤ B / 2^n) :
    ∃ L : ℝ, Tendsto P atTop (𝓝 L) ∧
      ∀ n : ℕ, P n - P (n+1) ≤ P n - L ∧ P n - L ≤ 2 * B / 2^n := by
  have ha : Antitone P := antitone_nat_of_succ_le fun n => sub_nonneg.mp (hs n).1
  have hm := adjusted (P:=P) (q:=2) (C:=2) hB (by norm_num) (by norm_num) (fun n => (hs n).2)
  have hb : BddBelow (Set.range P) := by
    refine ⟨P 0 - 2*B/2^0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (hm (Nat.zero_le n)).trans (sub_le_self _ (by positivity))
  have ht := tendsto_atTop_ciInf ha hb
  exact ⟨_, ht, fun n => ⟨sub_le_sub_left (ha.le_of_tendsto ht (n+1)) _,
    tail_le (by norm_num : (1:ℝ) < 2) ht hm n⟩⟩

theorem excess {P : ℕ → ℝ} {B L : ℝ} (hB : 0 ≤ B) (ht : Tendsto P atTop (𝓝 L))
    (hs : ∀ n : ℕ, P n - P (n+1) ≤ B / 16^n) : P 0 - L ≤ 16 / 15 * B := by
  have hm := adjusted (C:=16/15) hB (by norm_num) (by norm_num) hs
  simpa only [pow_zero, div_one] using tail_le (by norm_num : (1:ℝ) < 16) ht hm 0

end Balance
