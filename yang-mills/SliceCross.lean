import SliceOdds
import SlicePins

/-! A pointwise bound for four densities descends to their marginal odds.
Independent resampling of the two sides factors the crossed product. -/
noncomputable section
namespace Slice
open MeasureTheory WilsonCut Real

variable {I X : Type} [Fintype I] [MeasurableSpace X] (μ : Measure X)

def Cross (p : Pair I X → ℝ) (s t a b : Finset I) (d : ℝ) : Prop :=
  ∀ z w : Pair I X, let u := mix s t z w
                    let f := pin μ p a b
                    |log (f z) + log (f u) - log (f (z.1,u.2)) - log (f (u.1,z.2))| ≤ d

theorem product_cross [IsProbabilityMeasure μ]
    (f : Pair I X → ℝ) (s t : Finset I) (z : Pair I X) :
    (∫ w, f (z.1,(mix s t z w).2) * f ((mix s t z w).1,z.2) ∂law I μ) =
      pin μ f Finset.univ t z * pin μ f s Finset.univ z := by
  let ν := Measure.pi (fun _ : I => μ)
  let A (x : I → X) := f (splice (· ∈ s) x z.1,z.2)
  let B (y : I → X) := f (z.1,splice (· ∈ t) y z.2)
  have hfull (u v : I → X) : splice (· ∈ (Finset.univ : Finset I)) u v = v := by
    funext i
    simp [splice]
  have ea : pin μ f s Finset.univ z = ∫ x, A x ∂ν := by
    unfold pin mix
    simp_rw [hfull]
    change (∫ w, A w.1 ∂ν.prod ν) = _
    rw [integral_fun_fst]
    simp
  have eb : pin μ f Finset.univ t z = ∫ y, B y ∂ν := by
    unfold pin mix
    simp_rw [hfull]
    change (∫ w, B w.2 ∂ν.prod ν) = _
    rw [integral_fun_snd]
    simp
  rw [ea, eb, mul_comm (∫ y, B y ∂ν), ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  exact mul_comm _ _

private theorem exp_bounds {x y u v d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (h : |log x + log y - log u - log v| ≤ d) :
    exp (-d) * (u*v) ≤ x*y ∧ x*y ≤ exp d * (u*v) := by
  have hp := div_pos (mul_pos hx hy) (mul_pos hu hv)
  have he : |log (x*y/(u*v))| ≤ d := by
    rw [log_div (mul_pos hx hy).ne' (mul_pos hu hv).ne', log_mul hx.ne' hy.ne',
      log_mul hu.ne' hv.ne', ← sub_sub]
    exact h
  rwa [abs_le, le_log_iff_exp_le hp, log_le_iff_le_exp hp, le_div_iff₀ (mul_pos hu hv),
    div_le_iff₀ (mul_pos hu hv)] at he

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [BorelSpace X] [IsProbabilityMeasure μ] {p : Pair I X → ℝ}

theorem log_odds [DecidableEq I] (hc : Continuous p) (hp : ∀ z, 0 < p z)
    {s t a b : Finset I} (hs : s ⊆ a) (ht : t ⊆ b) {d : ℝ}
    (h : Cross μ p s t a b d) (z : Pair I X) : |log (odds μ p s t a b z)| ≤ d := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let f := pin μ p a b
  let L (w : Pair I X) := f z * f (mix s t z w)
  let R (w : Pair I X) := f (z.1,(mix s t z w).2) * f ((mix s t z w).1,z.2)
  have hf : Continuous f := pin_cont μ hc a b
  have hf' : ∀ u, 0 < f u := pin_pos μ hc hp a b
  have hm : Continuous (fun w => mix s t z w) :=
    (mix_cont s t).comp (continuous_const.prodMk continuous_id)
  have hl : Integrable L (law I μ) :=
    (continuous_const.mul (hf.comp hm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hr : Integrable R (law I μ) :=
    ((hf.comp (continuous_const.prodMk hm.snd)).mul
      (hf.comp (hm.fst.prodMk continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb (w : Pair I X) : exp (-d) * R w ≤ L w ∧ L w ≤ exp d * R w :=
    exp_bounds (hf' _) (hf' _) (hf' _) (hf' _) (h z w)
  have h₁ := integral_mono (hr.const_mul (exp (-d))) hl (fun w => (hb w).1)
  have h₂ := integral_mono hl (hr.const_mul (exp d)) (fun w => (hb w).2)
  have he : (∫ w, L w ∂law I μ) = pin μ p a b z * pin μ p s t z := by
    unfold L
    rw [integral_const_mul]
    change f z * pin μ (pin μ p a b) s t z = _
    rw [pin_pin μ hc, Finset.inter_eq_right.mpr hs, Finset.inter_eq_right.mpr ht]
  have hg : (∫ w, R w ∂law I μ) = pin μ p a t z * pin μ p s b z := by
    refine (product_cross μ f s t z).trans ?_
    unfold f
    rw [pin_pin μ hc, pin_pin μ hc, Finset.inter_univ, Finset.inter_univ,
      Finset.inter_eq_right.mpr hs, Finset.inter_eq_right.mpr ht]
  rw [he, integral_const_mul, hg] at h₁ h₂
  have hd := mul_pos (pin_pos μ hc hp a t z) (pin_pos μ hc hp s b z)
  have ho : 0 < odds μ p s t a b z :=
    div_pos (mul_pos (hf' z) (pin_pos μ hc hp s t z)) hd
  rw [abs_le, le_log_iff_exp_le ho, log_le_iff_le_exp ho, odds,
    le_div_iff₀ hd, div_le_iff₀ hd]
  exact ⟨h₁,h₂⟩

end Slice
