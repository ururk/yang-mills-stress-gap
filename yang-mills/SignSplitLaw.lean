import SignBase

/-! A split one-link law. The map may have a kernel. Surjectivity and
left invariance suffice to identify its pushforward with normalized Haar. -/
noncomputable section
namespace Signs
open YangMills (Axis GaugeGroup Directions)
open MeasureTheory
open scoped ENNReal WilsonCut Matrix.Norms.Frobenius

structure Split (g h : GaugeGroup) (c r : ℝ) where
  φ : h.image × ZMod 2 → g.image
  measurable : Measurable φ
  onto : Function.Surjective φ
  mul (u v : h.image) (a b : ZMod 2) : φ (u*v,a+b) = φ (u,a)*φ (v,b)
  cost (u : h.image) (a : ZMod 2) :
    1 - (φ (u,a)).val.val.trace.re / ((g.n+1 : ℕ) : ℝ) =
      c * (1 - u.val.val.trace.re / ((h.n+1 : ℕ) : ℝ)) + if a = 0 then 0 else r

def coin : Measure (ZMod 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count

instance coin_probability : IsProbabilityMeasure coin := by
  constructor
  simp [coin, ZMod.card, ENNReal.inv_mul_cancel]

instance coin_invariant : coin.IsAddLeftInvariant := by
  unfold coin
  infer_instance

variable {g h : GaugeGroup} {c r : ℝ}

theorem Split.one_link (S : Split g h c r) (μ : Measure g.image) (ν : Measure h.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] :
    MeasurePreserving S.φ (ν.prod coin) μ := by
  let ρ := (ν.prod coin).map S.φ
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map S.measurable.aemeasurable
  have : ρ.IsMulLeftInvariant := by
    constructor
    intro y
    obtain ⟨⟨u,a⟩,rfl⟩ := S.onto y
    have ht := (measurePreserving_mul_left ν u).prod (measurePreserving_add_left coin a)
    unfold ρ
    rw [Measure.map_map (measurable_const_mul _) S.measurable]
    have he : (S.φ (u,a) * ·) ∘ S.φ =
        S.φ ∘ Prod.map (u * ·) (a + ·) := by
      funext p
      exact (S.mul u p.1 a p.2).symm
    rw [he, ← Measure.map_map S.measurable ht.measurable, ht.map_eq]
  have hu := Measure.isMulInvariant_eq_smul_of_compactSpace ρ μ
  have hv := congrArg (fun m : Measure g.image => m Set.univ) hu
  simp only [Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
    ENNReal.one_eq_coe] at hv
  refine ⟨S.measurable, ?_⟩
  change ρ = μ
  simpa [← hv] using hu

def Split.merge (S : Split g h c r) {l : Rect.Size}
    (z : Rect.Configuration h l × Links l) : Rect.Configuration g l :=
  fun e => S.φ (z.1 e, z.2 e)

theorem Split.merge_mp (S : Split g h c r) (μ : Measure g.image) (ν : Measure h.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (l : Rect.Size) :
    MeasurePreserving (S.merge (l := l))
      ((Rect.prior h l ν).prod (Measure.pi fun _ : Rect.Site l × Axis => coin))
      (Rect.prior g l μ) := by
  have hprod := measurePreserving_arrowProdEquivProdArrow h.image (ZMod 2)
    (Rect.Site l × Axis) (fun _ => ν) (fun _ => coin)
  exact (measurePreserving_pi (fun _ : Rect.Site l × Axis => ν.prod coin)
    (fun _ => μ) (fun _ => S.one_link μ ν)).comp hprod.symm

end Signs
