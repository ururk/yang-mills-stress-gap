import CoreGauss

/-! Bounds for a spatial Fourier slice supported inside a thickened light cone.
The strip estimate is stated with an arbitrary linear slack, so polynomial
growth in the time variable is allowed. -/

open Filter MeasureTheory Set Metric
open scoped Topology

noncomputable section
namespace StressGap

structure Causal (F : Slice) : Prop where
  continuous (p : ℂ) : Continuous (fun s : ℝ => F s p)
  entire (s : ℝ) : Differentiable ℂ (F s)
  growth (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (p : ℂ), |p.im| ≤ R →
      ‖F s p‖ ≤ C * Real.exp ((R + δ) * |s|)

/-- Local uniform domination gives differentiability under the integral.
Cauchy's estimate on unit circles supplies the derivative bound. -/
theorem entire_integral {α : Type*} [MeasurableSpace α] {ν : Measure α} (J : α → ℂ → ℂ)
    (hm : ∀ p, AEStronglyMeasurable (fun s => J s p) ν)
    (hd : ∀ s, Differentiable ℂ (J s))
    (hb : ∀ R : ℝ, 0 < R → ∃ B : α → ℝ, Integrable B ν ∧
      ∀ s (p : ℂ), |p.im| ≤ R → ‖J s p‖ ≤ B s) :
    Differentiable ℂ (fun p => ∫ s, J s p ∂ν) := by
  intro p
  obtain ⟨B, hi, hB⟩ := hb (‖p‖ + 2) (by positivity)
  have hint : Integrable (fun s => J s p) ν :=
    hi.mono' (hm p) (ae_of_all _ fun s =>
      hB s p ((Complex.abs_im_le_norm p).trans (by linarith)))
  have hmeas : AEStronglyMeasurable (fun s => deriv (J s) p) ν := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] p)
      (f := fun z s => slope (J s) p z) (fun z => ?_) ?_
    · simp only [slope_def_field, div_eq_mul_inv]
      exact ((hm z).sub (hm p)).mul (aestronglyMeasurable_const (b := (z - p)⁻¹))
    · exact ae_of_all _ fun s => hasDerivAt_iff_tendsto_slope.mp (hd s p).hasDerivAt
  have hbound (s : α) (z : ℂ) (hz : z ∈ ball p 1) : ‖deriv (J s) z‖ ≤ B s := by
    refine le_trans (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (c := z) (C := B s) one_pos (hd s).diffContOnCl ?_) (div_one _).le
    intro w hw
    apply hB
    apply (Complex.abs_im_le_norm w).trans
    have hwp : dist w p ≤ 2 := by
      have h₁ : dist w z = 1 := mem_sphere.mp hw
      have h₂ : dist z p < 1 := mem_ball.mp hz
      linarith [dist_triangle w z p]
    rw [dist_eq_norm] at hwp
    linarith [norm_sub_norm_le w p]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z s => J s z) (F' := fun z s => deriv (J s) z)
    (ball_mem_nhds p one_pos) (Eventually.of_forall hm) hint hmeas
    (ae_of_all _ hbound) hi
    (ae_of_all _ fun s z _ => (hd s z).hasDerivAt)).2.differentiableAt

lemma temporal_tail_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun s : ℝ => Real.exp (-δ * |s|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_congr_fun ?_ measurableSet_Iic).mpr (integrableOn_exp_mul_Iic hδ 0)
    intro s hs
    simp only [abs_of_nonpos (mem_Iic.mp hs), neg_mul_neg]
  · refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0)
    intro s hs
    simp only [abs_of_pos (mem_Ioi.mp hs)]

lemma kernel_norm (μ : ℝ) (N : ℕ) (s : ℝ) :
    ‖kernel μ N s‖ = Real.exp (-s^2 / (2 * (N : ℝ))) := by
  have he : -(s : ℂ)^2 / (2 * (N : ℂ)) = ((-s^2 / (2 * (N : ℝ)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [kernel, Complex.norm_exp, he, Complex.sub_re, Complex.ofReal_re]
  simp [Complex.mul_re, Complex.mul_im]

lemma gaussian_strip (s R δ n : ℝ) (hn : 0 < n) :
    (R + δ) * |s| + -s^2 / (2 * n) ≤ n * ((R + 2*δ)^2 / 2) + -δ * |s| := by
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 2 * n)]
  nlinarith [sq_nonneg ((R + 2*δ)*n - |s|), sq_abs s]

namespace Causal

variable {F : Slice}

/-- An integrable envelope, uniform on a horizontal strip. -/
lemma kernel_bound {δ R C : ℝ} (hC : 0 < C)
    (hg : ∀ (s : ℝ) (p : ℂ), |p.im| ≤ R → ‖F s p‖ ≤ C * Real.exp ((R + δ) * |s|))
    (μ : ℝ) {N : ℕ} (hN : 0 < N) (s : ℝ) (p : ℂ) (hp : |p.im| ≤ R) :
    ‖F s p * kernel μ N s‖ ≤
      C * Real.exp ((N : ℝ) * ((R + 2*δ)^2 / 2)) * Real.exp (-δ * |s|) := by
  rw [norm_mul, kernel_norm]
  refine le_trans (mul_le_mul_of_nonneg_right (hg s p hp) (Real.exp_pos _).le) ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (gaussian_strip s R δ N (by positivity))) hC.le

theorem gauss_entire (h : Causal F) (μ : ℝ) {N : ℕ} (hN : 0 < N) :
    Differentiable ℂ (gauss F μ N) := by
  refine entire_integral (ν := volume) (fun s p => F s p * kernel μ N s) ?_ ?_ ?_
  · intro p
    have hk : Continuous (kernel μ N) := by unfold kernel; fun_prop
    exact ((h.continuous p).mul hk).aestronglyMeasurable
  · intro s
    exact (h.entire s).mul_const _
  · intro R hR
    obtain ⟨C, hC, hg⟩ := h.growth R 1 hR one_pos
    exact ⟨_, (temporal_tail_integrable one_pos).const_mul
      (C * Real.exp ((N : ℝ) * ((R + 2*1)^2 / 2))), kernel_bound hC hg μ hN⟩

theorem gauss_bound (h : Causal F) {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℂ, |p.im| ≤ μ →
      ‖gauss F μ N p‖ ≤ Real.exp ((N : ℝ) * (μ^2 / 2 + ε)) := by
  have hd : Tendsto (fun δ : ℝ => (μ + 2*δ)^2 / 2) (𝓝[>] 0) (𝓝 (μ^2 / 2)) := by
    have hcont : Continuous (fun δ : ℝ => (μ + 2*δ)^2 / 2) := by fun_prop
    simpa [ContinuousWithinAt] using hcont.continuousWithinAt (x := 0) (s := Ioi 0)
  obtain ⟨δ, hlt, hδ⟩ := ((hd.eventually (gt_mem_nhds
    (show μ^2 / 2 < μ^2 / 2 + ε by linarith))).and self_mem_nhdsWithin).exists
  obtain ⟨C, hC, hg⟩ := h.growth μ δ hμ hδ
  let A := (μ + 2*δ)^2 / 2
  let B := μ^2 / 2 + ε
  let M := C * ∫ s : ℝ, Real.exp (-δ * |s|)
  have hBA : 0 < B - A := sub_pos.mpr hlt
  have hexp : Tendsto (fun N : ℕ => Real.exp ((N : ℝ) * (B - A))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hBA)
  filter_upwards [hexp.eventually (eventually_ge_atTop M),
    eventually_gt_atTop (0 : ℕ)] with N hM hN
  intro p hp
  have hbound := norm_integral_le_of_norm_le
    ((temporal_tail_integrable hδ).const_mul (C * Real.exp ((N : ℝ) * A)))
    (f := fun s => F s p * kernel μ N s) (ae_of_all _ fun s => kernel_bound hC hg μ hN s p hp)
  refine hbound.trans ?_
  rw [integral_const_mul]
  calc
    _ = M * Real.exp ((N : ℝ) * A) := by unfold M; ring
    _ ≤ Real.exp ((N : ℝ) * (B - A)) * Real.exp ((N : ℝ) * A) :=
      mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le
    _ = Real.exp ((N : ℝ) * B) := by rw [← Real.exp_add]; congr 1; ring

end Causal
end StressGap
