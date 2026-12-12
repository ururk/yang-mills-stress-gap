import CoreGauss

/-! Real derivatives of a frequency Gaussian. The loss of one unit of variance
in the exponent absorbs all polynomial weights, uniformly over frequency. -/
noncomputable section
namespace StressGap
open Filter
open scoped ContDiff

def packet (N : ℕ) (x : ℝ) : ℝ := Real.exp (-(N:ℝ) * x^2 / 2)
private def mon (N k : ℕ) (x : ℝ) : ℝ := x^k * packet N x

theorem smooth_packet (N : ℕ) : ContDiff ℝ ∞ (packet N) := by
  unfold packet
  fun_prop

private theorem smooth_mon (N k j : ℕ) : ContDiff ℝ j (mon N k) := by
  unfold mon packet
  fun_prop

private theorem dmon (N k : ℕ) :
    deriv (mon N k) = (fun x => (k:ℝ) * mon N (k-1) x) - (fun x => (N:ℝ) * mon N (k+1) x) := by
  funext x
  have hx := (((hasDerivAt_pow 2 x).const_mul (-(N:ℝ))).div_const 2).exp
  have h := ((hasDerivAt_pow k x).mul hx).deriv
  unfold mon packet
  refine h.trans ?_
  simp only [Pi.sub_apply, pow_succ, Nat.cast_ofNat, Nat.reduceSub]
  ring

private theorem pow_est (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : ℝ, |x|^k ≤ C * Real.exp (x^2/2) := by
  refine ⟨k.factorial * Real.exp 1, by positivity, fun x => ?_⟩
  have hx : |x| ≤ 1 + x^2/2 := by nlinarith [sq_nonneg (|x|-1), sq_abs x]
  have he := (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
    (Real.pow_div_factorial_le_exp _ ((abs_nonneg x).trans hx) k)
  rw [Real.exp_add] at he
  exact (pow_le_pow_left₀ (abs_nonneg x) hx k).trans (he.trans (le_of_eq (by ring)))

private theorem mon_est (k j l : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ x : ℝ,
    |x|^k * |iteratedDeriv j (mon N l) x| ≤
      C * (N:ℝ)^j * Real.exp (-((N:ℝ)-1) * x^2 / 2) := by
  induction j generalizing l with
  | zero =>
    obtain ⟨C, hC, h⟩ := pow_est (k+l)
    refine ⟨C, hC, fun N _ x => ?_⟩
    rw [iteratedDeriv_zero, mon, packet, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
      ← mul_assoc, ← pow_add, pow_zero, mul_one]
    refine (mul_le_mul_of_nonneg_right (h x) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  | succ j ih =>
    obtain ⟨C, hc, h⟩ := ih (l-1)
    obtain ⟨D, hd, h'⟩ := ih (l+1)
    refine ⟨l * C + D, by positivity, fun N hN x => ?_⟩
    have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hf : ContDiff ℝ j (fun x => (l:ℝ) * mon N (l-1) x) :=
      contDiff_const.mul (smooth_mon _ _ _)
    have hg : ContDiff ℝ j (fun x => (N:ℝ) * mon N (l+1) x) :=
      contDiff_const.mul (smooth_mon _ _ _)
    rw [iteratedDeriv_succ', dmon, iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ |x|^k))
    rw [mul_add, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast,
      mul_left_comm _ (l:ℝ), mul_left_comm _ (N:ℝ)]
    have h0 := (h N hN x).trans (le_mul_of_one_le_left (by positivity) h1)
    refine (add_le_add (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg l))
      (mul_le_mul_of_nonneg_left (h' N hN x) (Nat.cast_nonneg N))).trans (le_of_eq ?_)
    rw [pow_succ]
    ring

theorem packet_est (k j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ x : ℝ,
    |x|^k * |iteratedDeriv j (packet N) x| ≤
      C * (N:ℝ)^j * Real.exp (-((N:ℝ)-1) * x^2 / 2) := by
  have he (N : ℕ) : mon N 0 = packet N := by ext x; simp [mon]
  simpa only [he] using mon_est k j 0

end StressGap
