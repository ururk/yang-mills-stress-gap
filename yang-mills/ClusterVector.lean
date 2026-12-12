import SlicePressure

/-! A vector probe of an amplitude controls a diagonal matrix element
of its Gram kernel by Cauchy–Schwarz. -/
noncomputable section
namespace Cluster
open MeasureTheory Slice

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.MetrizableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {v : X → X → ℝ}

def form (μ : Measure X) (v : X → X → ℝ) (u : X → ℝ) :=
  ∫ x, ∫ y, v x y * (u x * u y) ∂μ ∂μ

private def image (μ : Measure X) (v : X → X → ℝ) (u : X → ℝ) (y : X) :=
  ∫ x, v x y * u x ∂μ

private theorem image_cont (hv : State μ v) {u : X → ℝ} (hu : Continuous u) :
    Continuous (image μ v u) :=
  integral_cont μ (f := fun y x => v x y * u x)
    ((hv.cont.comp (continuous_snd.prodMk continuous_fst)).mul (hu.comp continuous_snd))

private theorem gram_form (hv : State μ v) {u : X → ℝ} (hu : Continuous u) :
    form μ (gram μ v) u = ∫ y, (image μ v u y)^2 ∂μ := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  let b := image μ v u
  have hb : Continuous b := image_cont hv hu
  have he (x : X) : (∫ z, gram μ v x z * (u x * u z) ∂μ) =
      ∫ y, v x y * u x * b y ∂μ := by
    let F := fun z y => (v x y * u x) * (v z y * u z)
    have hf : Continuous (Function.uncurry F) :=
      (((section_cont hv x).comp continuous_snd).mul continuous_const).mul
        (hv.cont.mul (hu.comp continuous_fst))
    refine Eq.trans ?_ ((integral_integral_swap (f := F)
      (compact_int (μ := μ.prod μ) hf)).trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [gram]
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun y => mul_mul_mul_comm _ _ _ _)
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [F,b,image]
      rw [integral_const_mul]
  unfold form
  simp_rw [he]
  rw [integral_integral_swap (f := fun x y => v x y * u x * b y)
    (compact_int (μ := μ.prod μ)
      ((hv.cont.mul (hu.comp continuous_fst)).mul (hb.comp continuous_snd)))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [integral_mul_const,sq]
  rfl

theorem form_nonneg (hv : State μ v) {u : X → ℝ} (hu : Continuous u) :
    0 ≤ form μ (gram μ v) u := by
  rw [gram_form hv hu]
  exact integral_nonneg fun _ => sq_nonneg _

theorem vector (hv : State μ v) {u : X → ℝ} (hu : Continuous u) :
    (form μ v u)^2 ≤ (∫ x, (u x)^2 ∂μ) * form μ (gram μ v) u := by
  have he : form μ v u = ∫ x, u x * image μ v u x ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [image]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [hv.symm y x, mul_left_comm]
  rw [he,gram_form hv hu]
  exact integral_cs μ hu (image_cont hv hu)

end Cluster
