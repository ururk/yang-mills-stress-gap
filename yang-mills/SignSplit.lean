import SignSplitLaw

/-! A direct-sum trace cost separates the rectangular Wilson partition
into the original matrix-group factor and a binary gauge factor. -/
noncomputable section
namespace Signs
open YangMills (Axis GaugeGroup Directions)
open MeasureTheory
open scoped ENNReal WilsonCut Matrix.Norms.Frobenius

variable {g h : GaugeGroup} {c r : ℝ} {l : Rect.Size}

lemma Split.inv (S : Split g h c r) (u : h.image) (a : ZMod 2) :
    (S.φ (u,a))⁻¹ = S.φ (u⁻¹,-a) := by
  have h1 : S.φ (1,0) = 1 :=
    mul_left_cancel (show S.φ (1,0) * S.φ (1,0) = S.φ (1,0) * 1 by
      rw [← S.mul, one_mul, zero_add, mul_one])
  apply inv_eq_of_mul_eq_one_left
  rw [← S.mul, inv_mul_cancel, neg_add_cancel, h1]

lemma Split.face (S : Split g h c r) (U : Rect.Configuration h l) (a : Links l)
    (p : Rect.Site l × Directions) :
    Rect.plaquette (S.merge (U,a)) p.1 p.2.val.1 p.2.val.2 =
      S.φ (Rect.plaquette U p.1 p.2.val.1 p.2.val.2, flux l a p) := by
  simp only [Rect.plaquette, Split.merge, S.inv, ← S.mul]
  congr 2
  change _ = curl a p.1 p.2.val.1 p.2.val.2
  unfold curl
  abel

lemma Split.boltzmann (S : Split g h c r) (β : ℝ) (U : Rect.Configuration h l) (a : Links l) :
    Real.exp (-β * Rect.wilsonEnergy (S.merge (U,a))) =
      Real.exp (-(c*β) * Rect.wilsonEnergy U) * weight (Real.exp (-r*β)) (flux l a) := by
  unfold Rect.wilsonEnergy weight
  rw [Finset.mul_sum, Finset.mul_sum, Real.exp_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [S.face, S.cost]
  split
  · rw [mul_one]
    congr 1
    ring
  · rw [← Real.exp_add]
    congr 1
    ring

theorem coin_integral (l : Rect.Size) (f : Links l → ℝ) :
    (∫ a, f a ∂Measure.pi (fun _ : Rect.Site l × Axis => coin)) =
      (∑ a, f a) / (Fintype.card (Links l) : ℝ) := by
  rw [integral_fintype Integrable.of_finite, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul]
  congr 1
  rw [measureReal_def, Measure.pi_singleton (fun _ : Rect.Site l × Axis => coin) a]
  simp [coin, Links, ZMod.card]

theorem factor (S : Split g h c r) (μ : Measure g.image) (ν : Measure h.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (l : Rect.Size) (β : ℝ) :
    Rect.normalizer μ l β = Rect.normalizer ν l (c*β) * partition l (Real.exp (-r*β)) := by
  have hm := S.merge_mp μ ν l
  have hc : Continuous (fun U : Rect.Configuration g l => Real.exp (-β * Rect.wilsonEnergy U)) :=
    (continuous_const.mul (Rect.continuous_energy g l)).rexp
  have hi := integral_map (μ := (Rect.prior h l ν).prod
    (Measure.pi fun _ : Rect.Site l × Axis => coin)) hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at hi
  refine hi.trans ?_
  unfold Rect.normalizer partition
  rw [← coin_integral l (fun a => weight (Real.exp (-r*β)) (flux l a)),
    ← integral_prod_mul (μ := Rect.prior h l ν)
    (ν := Measure.pi fun _ : Rect.Site l × Axis => coin)
    (fun U => Real.exp (-(c*β) * Rect.wilsonEnergy U))
    (fun a => weight (Real.exp (-r*β)) (flux l a))]
  exact integral_congr_ae (ae_of_all _ fun z => S.boltzmann β z.1 z.2)

end Signs
