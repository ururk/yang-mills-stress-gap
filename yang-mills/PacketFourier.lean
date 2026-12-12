import Frequency
import GaussianJets

/-! A Gaussian in the temporal-frequency test space. -/
noncomputable section
namespace StressGap
open Filter MeasureTheory

theorem rapid_packet {N : ℕ} (hN : 1 ≤ N) : Rapid (packet N) := by
  refine ⟨smooth_packet N, fun k j => ?_⟩
  obtain ⟨C, hc, h⟩ := packet_est k j
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨C * (N:ℝ)^j, fun x => (h N hN x).trans ?_⟩
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr h1)) (sq_nonneg _)) (by norm_num)))

theorem packet_transform (s : ℝ) {N : ℕ} (hN : 0 < N) :
    (∫ x : ℝ, Complex.exp (-Complex.I * (s : ℂ) * x) * (packet N x : ℂ)) =
      (Real.sqrt (2 * Real.pi / N) : ℂ) * Complex.exp (-(s : ℂ)^2 / (2 * (N:ℂ))) := by
  have hb : 0 < ((N:ℂ) / 2).re := by simp; positivity
  have he (x : ℝ) : (packet N x : ℂ) = Complex.exp (-((N:ℂ)/2) * (x:ℂ)^2) := by
    rw [packet, Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  have hs : -Complex.I * (s:ℂ) = Complex.I * (-(s:ℂ)) := by ring
  simp_rw [he, hs]
  rw [fourierIntegral_gaussian hb (-(s:ℂ)), Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  congr 2
  · push_cast
    ring
  · push_cast
    ring
  · congr 1 <;> ring

theorem pairing_packet (F : Slice) (μ p : ℝ) {N : ℕ} (hN : 0 < N) :
    pairing F μ p (packet N) = (Real.sqrt (2 * Real.pi / N) : ℂ) * gauss F μ N (p:ℂ) := by
  unfold pairing gauss
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [packet_transform s hN, kernel, sub_eq_add_neg, Complex.exp_add]
  simp only [neg_mul]
  ring

theorem gauss_le_pairing (F : Slice) (μ p : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ‖gauss F μ N (p:ℂ)‖ ≤ (N:ℝ) * ‖pairing F μ p (packet N)‖ := by
  rw [pairing_packet F μ p hN, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
  apply le_mul_of_one_le_left (norm_nonneg _)
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  rw [← div_le_iff₀' hn]
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [div_pow, div_le_div_iff₀ (by positivity) hn]
  have hπ := Real.pi_gt_three
  nlinarith [mul_le_mul_of_nonneg_right hπ.le (sq_nonneg (N:ℝ))]

theorem absorb_powers (C : ℝ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, C * (N:ℝ)^d ≤ Real.exp ((N:ℝ)*ε) := by
  have ht := (tendsto_exp_mul_div_rpow_atTop (d:ℝ) ε hε).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop C), eventually_gt_atTop (0:ℕ)] with N h hN
  change C ≤ Real.exp (ε * N) / (N:ℝ)^(d:ℝ) at h
  rw [Real.rpow_natCast] at h
  rw [mul_comm (N:ℝ) ε]
  exact (le_div_iff₀ (by positivity)).mp h

end StressGap
