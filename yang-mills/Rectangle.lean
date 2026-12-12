import Barrier

/-! A finite-N maximum modulus inequality. No asymptotic error term is hidden
in the conclusion. A single Gaussian transform satisfying both boundary
estimates with a sufficiently small error cannot carry a constant charge. -/
noncomputable section
namespace StressGap
open Set Metric Bornology
open scoped ComplexConjugate Complex

lemma rectangle_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {B : ℝ}
    (hv : ∀ z : ℂ, |z.re| = Real.pi/2 → |z.im| ≤ 10 → ‖f z‖ ≤ B)
    (hh : ∀ z : ℂ, |z.re| ≤ Real.pi/2 → |z.im| = 10 → ‖f z‖ ≤ B) :
    ‖f 0‖ ≤ B := by
  have hx : 0 < Real.pi / 2 := by positivity
  have hy : (0:ℝ) < 10 := by norm_num
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo (-(Real.pi/2)) (Real.pi/2)).reProdIm (isBounded_Ioo (-10) 10))
    hf.diffContOnCl
  · intro z hz
    rw [Complex.frontier_reProdIm, closure_Ioo (neg_lt_self hx).ne, closure_Ioo (neg_lt_self hy).ne,
      frontier_Ioo (neg_lt_self hx), frontier_Ioo (neg_lt_self hy)] at hz
    rcases hz with h | h
    · exact hh z (abs_le.mpr h.1) ((abs_eq hy.le).mpr (Or.symm h.2))
    · exact hv z ((abs_eq hx.le).mpr (Or.symm h.1)) (abs_le.mpr h.2)
  · exact subset_closure ⟨⟨neg_lt_zero.mpr hx, hx⟩, ⟨neg_lt_zero.mpr hy, hy⟩⟩

theorem maximum {G : ℂ → ℂ} {μ t ε : ℝ} (hμ : 0 < μ) (ht : 0 < t)
    (hG : Differentiable ℂ G)
    (causal : ∀ p : ℂ, |p.im| ≤ μ → ‖G p‖ ≤ Real.exp (t * (μ^2/2 + ε)))
    (spectral : ∀ p : ℝ, |p| ≤ μ →
      ‖G (p:ℂ)‖ ≤ Real.exp (t * (-(μ - scale μ + |p|)^2 / 2 + ε))) :
    ‖G 0‖ ≤ Real.exp (t * (-(μ^2)/2 - μ * scale μ + ε)) := by
  let f := fun z => G (arg μ z) * Complex.exp (-(t:ℂ) * barrier μ z)
  have hf : Differentiable ℂ f :=
    (hG.comp (arg_entire μ)).mul (((barrier_entire μ).const_mul (-(t:ℂ))).cexp)
  have norm_f (z : ℂ) : ‖f z‖ = ‖G (arg μ z)‖ * Real.exp (-t * (barrier μ z).re) := by
    simp [f, Complex.norm_exp, Complex.mul_re]
  have side (z : ℂ) (b : ℝ) (hb : b ≤ (barrier μ z).re)
      (h : ‖G (arg μ z)‖ ≤ Real.exp (t * (b+ε))) : ‖f z‖ ≤ Real.exp (t*ε) := by
    rw [norm_f]
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hb ht.le])
  have h0 : ‖f 0‖ ≤ Real.exp (t*ε) := by
    apply rectangle_bound hf
    · intro z hx hy
      obtain ⟨him, hr, hb⟩ := vertical hμ hx hy
      apply side z _ hb
      have he : ((arg μ z).re : ℂ) = arg μ z := by
        apply Complex.ext <;> simp [him]
      have hs := spectral _ hr
      rw [he] at hs
      exact hs
    · intro z hx hy
      obtain ⟨hi, hb⟩ := horizontal hμ hx hy
      exact side z _ hb (causal _ hi)
  rw [norm_f, arg_zero] at h0
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-t * (barrier μ 0).re))
  refine h0.trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (center hμ) ht.le]

end StressGap
