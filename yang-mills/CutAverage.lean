import CutCompact
import CutSwap
import CutGeometry

/-! Averaging a half-lattice function over the interior variables.
The two fixed slices remain in the outer integral. -/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson MeasureTheory
open scoped Classical

variable {g : GaugeGroup} {l : ℕ+}

/-- A function of the positive half, possibly including both boundary slices. -/
def Half {X : Type*} (F : Configuration g l → X) : Prop :=
  ∀ U V, (∀ e, ¬ pos (mirror e) → U e = V e) → F U = F V

def avg (μ : Measure g.image) (F : Configuration g l → ℂ) (U : Configuration g l) : ℂ :=
  ∫ V, F (splice pos U V) ∂(Measure.pi fun _ => μ)

theorem avg_continuous (μ : Measure g.image) [IsProbabilityMeasure μ]
    {F : Configuration g l → ℂ} (hf : Continuous F) : Continuous (avg μ F) := by
  have hc := continuous_parametric_integral_of_continuous
    (μ := (Measure.pi fun _ : Site l × Axis => μ))
    (f := fun U V => F (splice pos U V)) (hf.comp (splice_continuous pos)) isCompact_univ
  rw [Measure.restrict_univ] at hc
  exact hc

theorem avg_fixed (μ : Measure g.image) {F : Configuration g l → ℂ}
    (hl : Even l.val) (h : Half F) (U : Configuration g l) :
    avg μ F (timeMirrorLinks U) = avg μ F U := by
  apply integral_congr_ae
  filter_upwards with V
  apply h
  intro e he
  by_cases hp : pos e
  · simp [splice,hp]
  simp [splice,hp,fixed hl U e hp he]

theorem avg_splice (μ : Measure g.image) (F : Configuration g l → ℂ)
    (U V : Configuration g l) : avg μ F (splice pos U V) = avg μ F U := by
  apply integral_congr_ae
  filter_upwards with W
  apply congrArg F
  funext e
  by_cases hp : pos e <;> simp [splice,hp]

theorem mirror_splice {X : Type*} {F : Configuration g l → X} (h : Half F)
    (U V : Configuration g l) :
    F (timeMirrorLinks (splice pos U V)) = F (timeMirrorLinks U) := by
  apply h
  rintro ⟨x,a⟩ ha
  by_cases he : a = timeAxis
  · simp only [mirror,he,if_true] at ha
    simp [timeMirrorLinks,he,splice,ha]
  simp only [mirror,he,if_false] at ha
  simp [timeMirrorLinks,he,splice,ha]

theorem mapped {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {R : X → Y} (h : MeasurePreserving R μ ν) {F : Y → ℂ} (hf : Continuous F) :
    (∫ x, F (R x) ∂μ) = ∫ y, F y ∂ν := by
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm

/-- Integrating out the positive variables leaves any function of the
negative half and the boundary unchanged. -/
theorem average_left (μ : Measure g.image) [IsProbabilityMeasure μ]
    {F G : Configuration g l → ℂ} (hf : Continuous F) (hg : Continuous G)
    (h : ∀ U V, G (splice pos U V) = G U) :
    (∫ U, F U * G U ∂(Measure.pi fun _ => μ)) =
      ∫ U, avg μ F U * G U ∂(Measure.pi fun _ => μ) := by
  let ν : Measure (Configuration g l) := Measure.pi fun _ => μ
  let f := fun z : Configuration g l × Configuration g l =>
    F (splice pos z.1 z.2) * G (splice pos z.1 z.2)
  have hc : Continuous f := (hf.mul hg).comp (splice_continuous pos)
  have hi : Integrable f (ν.prod ν) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← mapped (F := fun U => F U * G U) (resample μ pos) (hf.mul hg)]
  refine (integral_prod f hi).trans ?_
  apply integral_congr_ae
  filter_upwards with U
  change (∫ V, F (splice pos U V) * G (splice pos U V) ∂ν) = _
  simp_rw [h]
  exact integral_mul_const _ _

end WilsonCut
