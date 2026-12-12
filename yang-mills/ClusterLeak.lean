import ClusterLabel

/-! Agreement on an intermediate section controls the integrated Gram
kernel. The baseline is the probability of matching two independent
labels, and the error is bounded by four times the failure probability. -/
noncomputable section
namespace Cluster
open MeasureTheory Slice

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {k : ℕ+}

def mass (μ : Measure X) (v : X → X → ℝ) (L : Labels X k) (i : Fin k.val) :=
  ∫ x, L.val i x * (row μ v x)^2 ∂μ

def failure (μ : Measure X) (v : X → X → ℝ) (L : Labels X k) :=
  ∫ x, leak μ v L x ∂μ

theorem mass_nonneg (μ : Measure X) (v : X → X → ℝ) (L : Labels X k) (i : Fin k.val) :
    0 ≤ mass μ v L i :=
  integral_nonneg fun x => mul_nonneg (L.nn i x) (sq_nonneg _)

theorem failure_nonneg (μ : Measure X) (v : X → X → ℝ) (L : Labels X k) :
    0 ≤ failure μ v L :=
  integral_nonneg (leak_nonneg μ v L)

variable [CompactSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {v : X → X → ℝ}

theorem mass_sum (hv : State μ v) (L : Labels X k) : ∑ i, mass μ v L i = 1 := by
  have hi (i : Fin k.val) : Integrable (fun x => L.val i x * (row μ v x)^2) μ :=
    compact_int ((L.cont i).mul ((row_cont hv).pow 2))
  unfold mass
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp only [← Finset.sum_mul, L.norm, one_mul, row_norm hv]

private theorem agreement_integral (hv : State μ v) (L : Labels X k) :
    (∫ z : X × X, agree L z.1 z.2 * ((row μ v z.1)^2 * (row μ v z.2)^2) ∂μ.prod μ) =
      ∑ i, (mass μ v L i)^2 := by
  let F (i : Fin k.val) (x : X) := L.val i x * (row μ v x)^2
  have hc (i) : Continuous (F i) := (L.cont i).mul ((row_cont hv).pow 2)
  have hi (i) : Integrable (fun z : X × X => F i z.1 * F i z.2) (μ.prod μ) :=
    compact_int (((hc i).comp continuous_fst).mul ((hc i).comp continuous_snd))
  calc
    _ = ∫ z : X × X, ∑ i, F i z.1 * F i z.2 ∂μ.prod μ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [agree, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_prod_mul (F i) (F i), sq]
      rfl

theorem purity_labels (hv : State μ v) (L : Labels X k) :
    purity μ v ≤ (∑ i, (mass μ v L i)^2) + 4 * failure μ v L := by
  let R (x : X) := (row μ v x)^2
  let F := leak μ v L
  have hr : Continuous R := (row_cont hv).pow 2
  have hf : Continuous F := leak_cont hv L
  have ha : Integrable (fun z : X × X => agree L z.1 z.2 * (R z.1 * R z.2)) (μ.prod μ) :=
    compact_int ((agree_cont L).mul ((hr.comp continuous_fst).mul (hr.comp continuous_snd)))
  have hx : Integrable (fun z : X × X => F z.1 * R z.2) (μ.prod μ) :=
    compact_int ((hf.comp continuous_fst).mul (hr.comp continuous_snd))
  have hy : Integrable (fun z : X × X => R z.1 * F z.2) (μ.prod μ) :=
    compact_int ((hr.comp continuous_fst).mul (hf.comp continuous_snd))
  have he : Integrable (fun z : X × X => 2 * (F z.1 * R z.2 + R z.1 * F z.2)) (μ.prod μ) :=
    (hx.add hy).const_mul _
  have hg : Integrable (fun z : X × X => (gram μ v z.1 z.2)^2) (μ.prod μ) :=
    compact_int ((gram_cont hv).pow 2)
  have hm : (∫ z : X × X, (gram μ v z.1 z.2)^2 ∂μ.prod μ) = purity μ v :=
    integral_prod _ hg
  have hn : (∫ x, R x ∂μ) = 1 := row_norm hv
  have hA : (∫ z : X × X, agree L z.1 z.2 * (R z.1 * R z.2) ∂μ.prod μ) =
      ∑ i, (mass μ v L i)^2 := agreement_integral hv L
  rw [← hm]
  calc
    _ ≤ ∫ z : X × X, agree L z.1 z.2 * (R z.1 * R z.2) +
          2 * (F z.1 * R z.2 + R z.1 * F z.2) ∂μ.prod μ :=
      integral_mono hg (ha.add he) (fun z => gram_label hv L z.1 z.2)
    _ = _ := by
      rw [integral_add ha he, hA, integral_const_mul, integral_add hx hy,
        integral_prod_mul F R, integral_prod_mul R F, hn]
      change _ + 2 * (failure μ v L * 1 + 1 * failure μ v L) = _
      ring

end Cluster
