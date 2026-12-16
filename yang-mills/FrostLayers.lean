import FrostPeel

/-! Omitting the closing step and all purely spatial plaquettes gives
an upper bound on the full Wilson integral in terms of single links. -/
noncomputable section
namespace Frost
open MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped Classical WilsonCut

theorem layers {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] {β : ℝ} (hb : 0 ≤ β) (l : Rect.Size) :
    ∃ n : ℕ, (3*Fintype.card (Rect.Site l) - n) * (l timeAxis).val ≤
        3*Fintype.card (Rect.Site l) ∧ n ≤ 3*Fintype.card (Rect.Site l) ∧
      Rect.normalizer μ l β ≤ (z μ β)^n := by
  obtain ⟨he,hc⟩ := openFaces_card l
  refine ⟨(openFaces l).card,he.le,hc,?_⟩
  have hi : Continuous (fun U : Rect.Configuration g l =>
      ∏ p ∈ openFaces l, Real.exp (-β * Seam.observable p U)) :=
    continuous_finsetProd _ fun p _ => (continuous_const.mul (Seam.observable_cont g p)).rexp
  have hm := peel μ β timeAxis (openFaces l) (fun _ hp => open_time hp)
    (F:=fun _ => (1:ℝ)) continuous_const (fun _ _ _ _ _ => rfl)
  simp only [mul_one,integral_const,probReal_univ,one_smul] at hm
  refine le_trans ?_ hm.le
  unfold Rect.normalizer
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (Slice.compact_int hi) (ae_of_all _ fun U => ?_)
  dsimp only
  rw [← Real.exp_sum,← Finset.mul_sum,Real.exp_le_exp]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hb)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun p _ _ => Mirror.face_nonneg p U)

end Frost
