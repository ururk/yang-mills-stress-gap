import SlicePins

/-! Normalization of the reciprocal odds on a rectangle of nested pins.
The first integration fixes the larger pair of coordinate sets. The
second leaves only the marginal on the opposite corner. -/
noncomputable section
namespace Slice
open MeasureTheory

variable {I X : Type} [Fintype I] [MeasurableSpace X] (μ : Measure X)

def odds (p : Pair I X → ℝ) (s t a b : Finset I) (z : Pair I X) :=
  pin μ p a b z * pin μ p s t z / (pin μ p a t z * pin μ p s b z)

open scoped Classical in
theorem pin_mix (p : Pair I X → ℝ) {s t a b : Finset I} (hs : s ⊆ a) (ht : t ⊆ b)
    (z w : Pair I X) : pin μ p s t (mix a b z w) = pin μ p s t z := by
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  apply congrArg p
  apply Prod.ext
  · funext i
    by_cases hi : i ∈ s
    · simp [mix, WilsonCut.splice, hi, hs hi]
    simp [mix, WilsonCut.splice, hi]
  · funext i
    by_cases hi : i ∈ t
    · simp [mix, WilsonCut.splice, hi, ht hi]
    simp [mix, WilsonCut.splice, hi]

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [BorelSpace X] [IsProbabilityMeasure μ] {p : Pair I X → ℝ}

theorem odds_pos (hc : Continuous p) (hp : ∀ z, 0 < p z) (s t a b : Finset I) (z : Pair I X) :
    0 < odds μ p s t a b z :=
  div_pos (mul_pos (pin_pos μ hc hp a b z) (pin_pos μ hc hp s t z))
    (mul_pos (pin_pos μ hc hp a t z) (pin_pos μ hc hp s b z))

theorem odds_cont (hc : Continuous p) (hp : ∀ z, 0 < p z) (s t a b : Finset I) :
    Continuous (odds μ p s t a b) :=
  ((pin_cont μ hc a b).mul (pin_cont μ hc s t)).div
    ((pin_cont μ hc a t).mul (pin_cont μ hc s b))
    (fun z => (mul_pos (pin_pos μ hc hp a t z) (pin_pos μ hc hp s b z)).ne')

theorem integrate_fixed (s t : Finset I) {f g : Pair I X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (he : ∀ z w, g (mix s t z w) = g z) :
    (∫ z, f z * g z ∂law I μ) = ∫ z, pin μ f s t z * g z ∂law I μ := by
  have hh : Continuous (fun z => f z * g z) := hf.mul hg
  refine (pin_integral μ hh s t).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [pin]
  simp_rw [he]
  exact integral_mul_const _ _

theorem inverse_norm [DecidableEq I] (hc : Continuous p) (hp : ∀ z, 0 < p z)
    {s t a b : Finset I} (hs : s ⊆ a) (ht : t ⊆ b) :
    (∫ z, p z / odds μ p s t a b z ∂law I μ) = ∫ z, p z ∂law I μ := by
  let q (z : Pair I X) := (odds μ p s t a b z)⁻¹
  let r (z : Pair I X) := pin μ p s b z / pin μ p s t z
  have hq : Continuous q := (odds_cont μ hc hp s t a b).inv₀
    (fun z => (odds_pos μ hc hp s t a b z).ne')
  have hr : Continuous r := (pin_cont μ hc s b).div (pin_cont μ hc s t)
    (fun z => (pin_pos μ hc hp s t z).ne')
  have eq (z w : Pair I X) : q (mix a b z w) = q z := by
    unfold q odds
    rw [pin_mix μ p (le_refl a) (le_refl b), pin_mix μ p hs ht,
      pin_mix μ p (le_refl a) ht, pin_mix μ p hs (le_refl b)]
  have er (z w : Pair I X) : r (mix s b z w) = r z := by
    unfold r
    rw [pin_mix μ p (le_refl s) (le_refl b), pin_mix μ p (le_refl s) ht]
  calc
    _ = ∫ z, p z * q z ∂law I μ := by simp only [q, div_eq_mul_inv]
    _ = ∫ z, pin μ p a b z * q z ∂law I μ := integrate_fixed μ a b hc hq eq
    _ = ∫ z, pin μ p a t z * r z ∂law I μ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [q, r, odds]
      rw [inv_div]
      field_simp [(pin_pos μ hc hp a b z).ne', (pin_pos μ hc hp s t z).ne']
    _ = ∫ z, pin μ (pin μ p a t) s b z * r z ∂law I μ :=
      integrate_fixed μ s b (pin_cont μ hc a t) hr er
    _ = ∫ z, pin μ p s b z ∂law I μ := by
      rw [pin_pin μ hc a t s b, Finset.inter_eq_right.mpr hs, Finset.inter_eq_left.mpr ht]
      exact integral_congr_ae (ae_of_all _ fun z =>
        mul_div_cancel₀ _ (pin_pos μ hc hp s t z).ne')
    _ = _ := pin_integral μ hc s b

end Slice
