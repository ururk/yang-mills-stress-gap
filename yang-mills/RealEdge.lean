import Cutoff
import GaussianJets

/-! Gaussian test bounds on the frequency support. We fix the cutoff width
after choosing the desired exponential error, uniformly in real momentum. -/
noncomputable section
namespace StressGap
open Filter
open scoped ContDiff Topology

theorem cut_packet_est {δ : ℝ} (hδ : 0 < δ) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 2*δ ≤ r → ∀ N : ℕ, 1 ≤ N → ∀ x : ℝ,
      |x|^k * |iteratedDeriv j (cut δ r * packet N) x| ≤
        C * (N:ℝ)^j * Real.exp (-((N:ℝ)-1) * (r-2*δ)^2 / 2) := by
  choose U hu hU using cut_uniform hδ
  choose V hv hV using packet_est k
  let C := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * U i * V (j-i)
  have hc : 0 ≤ C := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hu i)) (hv _)
  refine ⟨C, hc, fun r hr N hN x => ?_⟩
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  rcases lt_or_ge |x| (r-2*δ) with hx | hx
  · have he : cut δ r * packet N =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [cut_zero hδ hx] with y hy
      rw [Pi.mul_apply, hy, zero_mul]
    rw [he.iteratedDeriv_eq j, iteratedDeriv_fun_const_zero, abs_zero, mul_zero]
    positivity
  have hex : Real.exp (-((N:ℝ)-1) * x^2 / 2) ≤
      Real.exp (-((N:ℝ)-1) * (r-2*δ)^2 / 2) := by
    rw [Real.exp_le_exp, ← sq_abs x]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hr) hx 2)
      (neg_nonpos.mpr (sub_nonneg.mpr hn))) (by norm_num)
  have hf : ContDiff ℝ j (cut δ r) := (cut_smooth hδ r).of_le (mod_cast le_top)
  have hg : ContDiff ℝ j (packet N) := (smooth_packet N).of_le (mod_cast le_top)
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  unfold C
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_mul, Nat.abs_cast, mul_left_comm]
  have hv' := hV (j-i) N hN x
  have hpow := pow_le_pow_right₀ hn (Nat.sub_le j i)
  have hVn := hv (j-i)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hU i r x) (Nat.cast_nonneg _))
    (hv'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow hVn) hex
      (Real.exp_pos _).le (by positivity))) (by positivity)
        (mul_nonneg (Nat.cast_nonneg _) (hu _))).trans (le_of_eq ?_)
  ring

theorem cut_packet_jets {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 2*δ ≤ r → ∀ N : ℕ, 1 ≤ N →
      jetBound (cut δ r * packet N) d
        (C * (N:ℝ)^d * Real.exp (-((N:ℝ)-1) * (r-2*δ)^2 / 2)) := by
  choose B hb hB using cut_packet_est hδ
  let I := Finset.range (d+1)
  let C := ∑ k ∈ I, ∑ j ∈ I, B k j
  have hc : 0 ≤ C := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hb k j
  refine ⟨C, hc, fun r hr N hN k hk j hj x => ?_⟩
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : B k j ≤ ∑ i ∈ I, B k i :=
    Finset.single_le_sum (f := B k) (fun i _ => hb k i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h2 : (∑ i ∈ I, B k i) ≤ C :=
    Finset.single_le_sum (f := fun l => ∑ i ∈ I, B l i)
      (fun l _ => Finset.sum_nonneg fun i _ => hb l i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact (hB k j r hr N hN x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (h1.trans h2) (pow_le_pow_right₀ hn hj)
      (by positivity) hc) (Real.exp_pos _).le)

lemma edge_loss {r δ μ ε : ℝ} (hδ : 0 < δ) (hr : 2*δ ≤ r) (hu : r ≤ 2*μ)
    (he : 4*μ*δ ≤ ε/2) (N : ℕ) :
    -((N:ℝ)-1) * (r-2*δ)^2 / 2 ≤ 2*μ^2 + N * (-r^2/2 + ε/2) := by
  have hsq : (r-2*δ)^2 ≤ (2*μ)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hsmall : -(r-2*δ)^2/2 ≤ -r^2/2 + ε/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hu hδ.le, sq_nonneg δ]
  nlinarith [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

end StressGap
