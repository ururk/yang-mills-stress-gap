import SliceRows

/-! Affinity and purity control each other. The common intermediate
quantity is the squared norm of the amplitude applied to its row norm. -/
noncomputable section
namespace Slice
open MeasureTheory

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.MetrizableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {v : X → X → ℝ}

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X] in
private theorem affinity_eq (μ : Measure X) (v : X → X → ℝ) :
    affinity μ v = ∫ x, projected μ v x * row μ v x ∂μ := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [projected]
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_right_comm _ _ _)

private theorem swap (μ : Measure X) [IsProbabilityMeasure μ] (f : X → X → ℝ)
    (hf : Continuous (Function.uncurry f)) :
    (∫ x, ∫ y, f x y ∂μ ∂μ) = ∫ y, ∫ x, f x y ∂μ ∂μ := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  exact integral_integral_swap (f := f) (compact_int hf)

private theorem projection (hv : State μ v) :
    (∫ x, ∫ z, gram μ v x z * (row μ v x * row μ v z) ∂μ ∂μ) =
      ∫ y, (projected μ v y)^2 ∂μ := by
  let m := row μ v
  let b := projected μ v
  have hm : Continuous m := row_cont hv
  have hb : Continuous b := projected_cont hv
  have he (x : X) : (∫ z, gram μ v x z * (m x * m z) ∂μ) =
      ∫ y, v x y * m x * b y ∂μ := by
    let F := fun z y => (v x y * m x) * (v y z * m z)
    have hf : Continuous (Function.uncurry F) :=
      (((section_cont hv x).comp continuous_snd).mul continuous_const).mul
        ((hv.cont.comp (continuous_snd.prodMk continuous_fst)).mul (hm.comp continuous_fst))
    refine Eq.trans ?_ ((swap μ F hf).trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [gram]
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [F]
      rw [hv.symm z y]
      ring
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [F, b, projected, m]
      rw [integral_const_mul]
  change (∫ x, ∫ z, gram μ v x z * (m x * m z) ∂μ ∂μ) = ∫ y, (b y)^2 ∂μ
  simp_rw [he]
  rw [swap μ (fun x y => v x y * m x * b y)
    ((hv.cont.mul (hm.comp continuous_fst)).mul (hb.comp continuous_snd))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [integral_mul_const, sq]
  apply congrArg (· * b y)
  exact integral_congr_ae (ae_of_all _ fun x => congrArg (· * m x) (hv.symm x y))

private theorem between (hv : State μ v) :
    (∫ y, (projected μ v y)^2 ∂μ)^2 ≤ purity μ v ∧
      purity μ v ≤ ∫ y, (projected μ v y)^2 ∂μ := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  let G := Function.uncurry (gram μ v)
  let M (p : X × X) := row μ v p.1 * row μ v p.2
  have hg : Continuous G := gram_cont hv
  have hm : Continuous M := ((row_cont hv).comp continuous_fst).mul
    ((row_cont hv).comp continuous_snd)
  have h1 : (∫ p, G p * M p ∂μ.prod μ) = ∫ y, (projected μ v y)^2 ∂μ :=
    (integral_prod _ (compact_int (hg.mul hm))).trans (projection hv)
  have h2 : (∫ p, (G p)^2 ∂μ.prod μ) = purity μ v :=
    integral_prod _ (compact_int (hg.pow 2))
  have h3 : (∫ p, (M p)^2 ∂μ.prod μ) = 1 := by
    simp only [M, mul_pow]
    rw [integral_prod_mul (fun x => (row μ v x)^2) (fun y => (row μ v y)^2),
      row_norm hv, one_mul]
  constructor
  · have h := integral_cs (μ.prod μ) hg hm
    rwa [h1,h2,h3,mul_one] at h
  · rw [← h1, ← h2]
    refine integral_mono (compact_int (hg.pow 2)) (compact_int (hg.mul hm)) ?_
    intro p
    have hn : 0 ≤ G p := integral_nonneg fun y => mul_nonneg (hv.pos p.1 y).le (hv.pos p.2 y).le
    change (G p)^2 ≤ G p * M p
    rw [sq]
    exact mul_le_mul_of_nonneg_left (gram_le hv p.1 p.2) hn

theorem sandwich (hv : State μ v) :
    0 ≤ affinity μ v ∧ affinity μ v ≤ 1 ∧
      (affinity μ v)^4 ≤ purity μ v ∧ purity μ v ≤ affinity μ v := by
  have h₀ (x : X) : 0 ≤ projected μ v x :=
    integral_nonneg fun y => mul_nonneg (hv.pos x y).le (Real.sqrt_nonneg _)
  have hm : Continuous (row μ v) := row_cont hv
  have hb : Continuous (projected μ v) := projected_cont hv
  obtain ⟨h₁,h₂⟩ := between hv
  rw [affinity_eq]
  refine ⟨integral_nonneg fun x => mul_nonneg (h₀ x) (Real.sqrt_nonneg _), ?_, ?_, ?_⟩
  · refine (integral_mono (compact_int (hb.mul hm)) (compact_int (hm.pow 2)) ?_).trans_eq
      (row_norm hv)
    intro x
    change projected μ v x * row μ v x ≤ (row μ v x)^2
    rw [sq]
    exact mul_le_mul_of_nonneg_right (projected_le hv x) (Real.sqrt_nonneg _)
  · have h := integral_cs μ hb hm
    rw [row_norm hv, mul_one] at h
    rw [show 4 = 2*2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans h₁
  · refine h₂.trans (integral_mono (compact_int (hb.pow 2)) (compact_int (hb.mul hm)) ?_)
    intro x
    change (projected μ v x)^2 ≤ projected μ v x * row μ v x
    rw [sq]
    exact mul_le_mul_of_nonneg_left (projected_le hv x) (h₀ x)

end Slice
