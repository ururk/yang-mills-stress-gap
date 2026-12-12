import MirrorBase
import MirrorHaar

/-! Rectangular site reflection positivity for the real, unnormalized
Wilson integral. We average the interior coordinates as in CutAverage,
leaving the two fixed spatial slices in the outer integral. -/
noncomputable section
namespace Mirror
open YangMills (Axis GaugeGroup timeAxis)
open Rect MeasureTheory
open WilsonCut (splice splice_continuous resample)
open scoped Classical WilsonCut Matrix.Norms.Frobenius

variable {g : GaugeGroup} {l : Size}

private def avg (μ : Measure g.image) (F : Configuration g l → ℝ) (U : Configuration g l) : ℝ :=
  ∫ V, F (splice pos U V) ∂(Measure.pi fun _ => μ)

private theorem avg_continuous (μ : Measure g.image) [IsProbabilityMeasure μ]
    {F : Configuration g l → ℝ} (hf : Continuous F) : Continuous (avg μ F) := by
  have hc := continuous_parametric_integral_of_continuous
    (μ := (Measure.pi fun _ : Site l × Axis => μ))
    (f := fun U V => F (splice pos U V)) (hf.comp (splice_continuous pos)) isCompact_univ
  rw [Measure.restrict_univ] at hc
  exact hc

private theorem avg_fixed (μ : Measure g.image) {F : Configuration g l → ℝ}
    (hl : Even (l timeAxis).val) (h : Local agree F) (U : Configuration g l) :
    avg μ F (timeMirrorLinks U) = avg μ F U := by
  apply integral_congr_ae
  filter_upwards with V
  apply h
  intro e he
  by_cases hp : pos e
  · simp [splice,hp]
  simp [splice,hp,fixed hl U e hp he]

private theorem avg_splice (μ : Measure g.image) (F : Configuration g l → ℝ)
    (U V : Configuration g l) : avg μ F (splice pos U V) = avg μ F U := by
  apply integral_congr_ae
  filter_upwards with W
  apply congrArg F
  funext e
  by_cases hp : pos e <;> simp [splice,hp]

private theorem mirror_splice {F : Configuration g l → ℝ} (h : Local agree F)
    (U V : Configuration g l) :
    F (timeMirrorLinks (splice pos U V)) = F (timeMirrorLinks U) := by
  apply h
  rintro ⟨x,a⟩ ha
  by_cases he : a = timeAxis
  · simp only [mirror,he,if_true] at ha
    simp [timeMirrorLinks,he,splice,ha]
  simp only [mirror,he,if_false] at ha
  simp [timeMirrorLinks,he,splice,ha]

private theorem mapped {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {R : X → Y} (h : MeasurePreserving R μ ν) {F : Y → ℝ} (hf : Continuous F) :
    (∫ x, F (R x) ∂μ) = ∫ y, F y ∂ν := by
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm

/-- Integrating out the positive variables leaves any function of the
negative half and the boundary unchanged. -/
private theorem average_left (μ : Measure g.image) [IsProbabilityMeasure μ]
    {F G : Configuration g l → ℝ} (hf : Continuous F) (hg : Continuous G)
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

private theorem haar_gram (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hl : Even (l timeAxis).val) {F G : Configuration g l → ℝ}
    (hf : Continuous F) (hg : Continuous G) (hF : Local agree F) (hG : Local agree G) :
    (∫ U, F U * G (timeMirrorLinks U) ∂prior g l μ) =
      ∫ U, avg μ F U * avg μ G U ∂prior g l μ := by
  have hr := mirror_continuous g l
  have ha := avg_continuous μ hf
  have h1 := average_left μ hf (G := fun U => G (timeMirrorLinks U))
    (hg.comp hr) (mirror_splice hG)
  have h2 := mapped (mirror_mp (l := l) μ)
    (F := fun U => avg μ F U * G (timeMirrorLinks U)) (ha.mul (hg.comp hr))
  have h3 := average_left μ hg ha (avg_splice μ F)
  simp only [avg_fixed μ hl hF,
    show ∀ U : Configuration g l, timeMirrorLinks (timeMirrorLinks U) = U
      from mirrorLinks_involutive g l] at h2
  refine h1.trans (h2.symm.trans ?_)
  simpa only [mul_comm] using h3

private theorem wilson_gram (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) (hl : Even (l timeAxis).val) :
    ∃ T : (Configuration g l → ℝ) → Configuration g l → ℝ,
      ∀ {F G : Configuration g l → ℝ}, Continuous F → Continuous G →
        Local agree F → Local agree G →
        form (prior g l μ) (Seam.base β) timeMirrorLinks F G =
          ∫ U, T F U * T G U ∂prior g l μ := by
  let d := (l timeAxis).val / 2
  have hd : d < (l timeAxis).val := Nat.div_lt_self (l timeAxis).property (by decide)
  let w := fun U : Configuration g l => Real.exp (-β * energy d U)
  have hc : Continuous w := (continuous_const.mul (energy_continuous g l d)).rexp
  have hw : Local agree w := by
    intro U V h
    unfold w
    rw [energy_eq d hd U V fun e he => h e ((active_iff hl e).mp he)]
  have hmul {F : Configuration g l → ℝ} (hF : Local agree F) :
      Local agree (fun U => w U * F U) := by
    intro U V h
    dsimp only
    rw [hw U V h, hF U V h]
  refine ⟨fun F => avg μ (fun U => w U * F U), ?_⟩
  intro F G hf hg hF hG
  refine Eq.trans ?_ (haar_gram μ hl (hc.mul hf) (hc.mul hg) (hmul hF) (hmul hG))
  apply integral_congr_ae
  filter_upwards with U
  change Real.exp (-β * wilsonEnergy U) * (F U * G (timeMirrorLinks U)) =
    (w U * F U) * (w (timeMirrorLinks U) * G (timeMirrorLinks U))
  rw [split_energy hl, mul_add, Real.exp_add]
  unfold w d
  ring

theorem rect_rp (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) {l : Rect.Size} (hl : Even (l timeAxis).val) :
    RP (Rect.prior g l μ) (Seam.base β) Rect.timeMirrorLinks agree := by
  obtain ⟨T, ht⟩ := wilson_gram μ β hl
  refine ⟨mirror_continuous g l, ?_, ?_⟩
  · intro F G hf hg hF hG
    rw [ht hf hg hF hG, ht hg hf hG hF]
    exact integral_congr_ae (ae_of_all _ fun U => mul_comm _ _)
  · intro F hf hF
    rw [ht hf hf hF hF]
    exact integral_nonneg fun _ => mul_self_nonneg _

end Mirror
