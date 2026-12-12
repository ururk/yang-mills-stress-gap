import CutProjection

/-!
An attained variational formula for the finite Wilson reflection form.
For a continuous boundary predictor, the loss from the optimum is exactly
the integrated squared error relative to the boundary projection.
-/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson MeasureTheory

variable {g : GaugeGroup} {l : ℕ+}

def score (μ : Measure g.image) (β : ℝ) (F X : Configuration g l → ℂ) : ℝ :=
  2 * (∫ U, star (X U) * F U ∂wilsonLaw g l β μ).re -
    ∫ U, ‖X U‖^2 ∂wilsonLaw g l β μ

private lemma squared_error (ν : Measure (Configuration g l)) [IsFiniteMeasure ν]
    {Y X : Configuration g l → ℂ} (hy : Continuous Y) (hx : Continuous X) :
    (∫ U, ‖Y U‖^2 ∂ν) -
      (2 * (∫ U, star (X U) * Y U ∂ν).re - ∫ U, ‖X U‖^2 ∂ν) =
    ∫ U, ‖Y U - X U‖^2 ∂ν := by
  have iy : Integrable (fun U => ‖Y U‖^2) ν :=
    (hy.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ix : Integrable (fun U => ‖X U‖^2) ν :=
    (hx.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have isum : Integrable (fun U => ‖Y U‖^2 + ‖X U‖^2) ν := iy.add ix
  have ic : Integrable (fun U => star (X U) * Y U) ν :=
    (hx.star.mul hy).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ir : Integrable (fun U => (star (X U) * Y U).re) ν := ic.re
  have hr : (∫ U, (star (X U) * Y U).re ∂ν) =
      (∫ U, star (X U) * Y U ∂ν).re := integral_re ic
  have he (z w : ℂ) : ‖z - w‖^2 = ‖z‖^2 + ‖w‖^2 - 2 * (star w * z).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, mul_comm (star w)]
    rfl
  simp_rw [he]
  rw [integral_sub isum (ir.const_mul 2), integral_add iy ix, integral_const_mul, hr]
  ring

theorem score_loss (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hl : Even l.val) (β : ℝ) {F : Configuration g l → ℂ} (hf : Continuous F) (hF : Half F) :
    ∃ Y, Continuous Y ∧ Boundary Y ∧ ∀ X, Continuous X → Boundary X →
      form μ β F F - score μ β F X = ∫ U, ‖Y U - X U‖^2 ∂wilsonLaw g l β μ := by
  let _ := wilson_probability g l β μ
  obtain ⟨P, hp⟩ := projection μ hl β
  obtain ⟨cy, by', he, hn⟩ := hp F hf hF
  refine ⟨P F, cy, by', ?_⟩
  intro X hx hX
  unfold score
  rw [hn, he X hx hX]
  exact squared_error _ cy hx

theorem maximal_score (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hl : Even l.val) (β : ℝ) {F : Configuration g l → ℂ} (hf : Continuous F) (hF : Half F) :
    (∃ X, Continuous X ∧ Boundary X ∧ score μ β F X = form μ β F F) ∧
    ∀ X, Continuous X → Boundary X → score μ β F X ≤ form μ β F F := by
  obtain ⟨Y, hy, hY, he⟩ := score_loss μ hl β hf hF
  constructor
  · refine ⟨Y, hy, hY, ?_⟩
    exact (sub_eq_zero.mp (by simpa using he Y hy hY : form μ β F F - score μ β F Y = 0)).symm
  · intro X hx hX
    rw [← sub_nonneg, he X hx hX]
    exact integral_nonneg fun _ => sq_nonneg _

theorem compare_iff (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hl : Even l.val) (β : ℝ) {F G : Configuration g l → ℂ}
    (hf : Continuous F) (hg : Continuous G) (hF : Half F) (hG : Half G)
    {c : ℝ} (hc : 0 ≤ c) :
    (∀ Y, Continuous Y → Boundary Y → ∃ X, Continuous X ∧ Boundary X ∧
      c * score μ β F Y ≤ score μ β G X) ↔ c * form μ β F F ≤ form μ β G G := by
  obtain ⟨⟨Y, hy, hY, eY⟩, f⟩ := maximal_score μ hl β hf hF
  obtain ⟨⟨X, hx, hX, eX⟩, k⟩ := maximal_score μ hl β hg hG
  constructor
  · intro h
    obtain ⟨A, ha, hA, hle⟩ := h Y hy hY
    rw [eY] at hle
    exact hle.trans (k A ha hA)
  · intro h B hb hB
    refine ⟨X, hx, hX, ?_⟩
    rw [eX]
    exact (mul_le_mul_of_nonneg_left (f B hb hB) hc).trans h

end WilsonCut
