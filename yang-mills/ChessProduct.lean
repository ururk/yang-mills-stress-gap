import ChessScore
import ChessGauge

/-! The tests with a single label have small joint expectation.
The parity bits of the label keep the gauge insertions disjoint. -/
noncomputable section
namespace Chess
open MeasureTheory Slice
open YangMills (GaugeGroup Axis)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size} (μ : Measure g.image)
  [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem probe_moment {β k q : ℝ} (hl : ∀ a, Even (l a).val)
    (hl' : ∀ a, 2 ≤ (l a).val)
    (hp : Real.exp (price μ β l - β / 16 * (1/k)) ≤ q)
    (hm : (∫ v, Real.exp (1 - k * Mirror.w v) ∂μ) ≤ q)
    (a : Axis) (ha : 0 < a) (b : Option Mark) (S : Finset (Rect.Site l))
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (vertices x a) (vertices y a)) :
    (∫ z, Bond.density β z * ∏ x ∈ S, probe β k a ha b x z ∂(Bond.prior₂ g l μ)) ≤
      (Rect.normalizer μ l β)^2 * q^S.card := by
  cases b with
  | none => exact twin_moment μ hl hp S
  | some u =>
    simp only [probe]
    rw [mixed_integral μ β k hl' a ha S (patch a u) (fun x _ => patch_opp hl' a ha u x) hs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (integral_nonneg (fun _ => (Real.exp_pos _).le)) hm _) (sq_nonneg _)

theorem shape_even (h : ℕ+) (i : Fin 4) (a : Axis) : Even (shape h i a).val := by
  simp only [shape,Rect.oriented,Function.comp_apply,Rect.sizes]
  exact (even_two_mul _).mul_right _

theorem score_moment (h : ℕ+) (i : Fin 4) {β k q : ℝ} (hq : 0 < q)
    (hp : Real.exp (price μ β (shape h i) - β / 16 * (1/k)) ≤ q)
    (hm : (∫ v, Real.exp (1 - k * Mirror.w v) ∂μ) ≤ q)
    (j : Label) (t : Finset (Grid (2*h.val))) :
    (∫ z, Bond.density β z * ∏ p ∈ t, score h i β k j p z ∂(Bond.prior₂ g (shape h i) μ)) ≤
      (Rect.normalizer μ (shape h i) β)^2 * q^t.card := by
  by_cases hc : ∀ p ∈ t, color p = j.2.1
  · have hj := place_injective h i j.1
    let S := t.image (place h i j.1)
    have hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        Disjoint (vertices x (axis j.1)) (vertices y (axis j.1)) := by
      intro x hx y hy hxy
      obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
      exact place_disjoint h i j.1 (fun e => hxy (congrArg _ e)) ((hc p hp').trans (hc r hr).symm)
    have he (z : Bond.Twins g (shape h i)) :
        (∏ p ∈ t, score h i β k j p z) =
          ∏ x ∈ S, probe β k (axis j.1) (axis_pos j.1) j.2.2 x z := by
      unfold S
      rw [Finset.prod_image hj.injOn]
      exact Finset.prod_congr rfl (fun p hpt => if_pos (hc p hpt))
    simp_rw [he]
    have hn : S.card = t.card := Finset.card_image_of_injective _ hj
    rw [← hn]
    exact probe_moment μ (shape_even h i) (Bond.sides h i) hp hm _ _ _ S hs
  push Not at hc
  obtain ⟨p,hpt,hc⟩ := hc
  have he (z : Bond.Twins g (shape h i)) : (∏ r ∈ t, score h i β k j r z) = 0 :=
    Finset.prod_eq_zero hpt (if_neg hc)
  simp only [he,mul_zero,integral_zero]
  positivity

end Chess
