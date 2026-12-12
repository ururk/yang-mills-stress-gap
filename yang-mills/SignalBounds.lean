import FieldTransfer
import Exclusion

/-! Integrable translated field products against joint test kernels. -/
noncomputable section
namespace StressGap
open YangMills MeasureTheory
open scoped SchwartzMap ContDiff

variable {H : HilbertSpace} {L : FieldLabels} {μ : ℝ} {f : 𝓢(ℝ, ℝ)} {g : Space → ℝ}

def translatedWord (A : WightmanTheory H L) (w : Word L)
    (l : L.carrier) (m : YangMills.TestFunction) (v : A.fields.domain) (y : ℝ × Space) :=
  prefixMap A w (A.fields.field l (SchwartzMap.compSubConstCLM ℂ (join y) m) v)

lemma translated_cont (A : WightmanTheory H L) (h : A.W1) (w : Word L)
    (l : L.carrier) (m : YangMills.TestFunction) (v : A.fields.domain) :
    Continuous (fun y => (translatedWord A w l m v y).val) :=
  (slot_continuous A h w l v).comp ((translate_continuous m).comp continuous_join)

lemma translated_int (μ : ℝ) (f : 𝓢(ℝ, ℝ)) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (A : WightmanTheory H L) (h : A.W1) (w : Word L)
    (l : L.carrier) (m : YangMills.TestFunction) (v : A.fields.domain) :
    Integrable (fun y => kernelTest μ f g y • (translatedWord A w l m v y).val) := by
  let S : YangMills.TestFunction →L[ℂ] H.carrier :=
    ⟨A.fields.domain.subtype.comp ((prefixMap A w).comp ((A.fields.field l).flip v)),
      slot_continuous A h w l v⟩
  obtain ⟨C, d, hC, hb⟩ := translate_growth S m
  apply ((kernel_weight μ f hg hc d).const_mul C).mono'
    ((kernel_continuous μ f hg hc).aestronglyMeasurable.smul
      (translated_cont A h w l m v).aestronglyMeasurable)
  filter_upwards with y
  change ‖kernelTest μ f g y • (translatedWord A w l m v y).val‖ ≤ _
  rw [norm_smul, mul_comm, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (hb (join y)).trans ?_
  rw [add_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (norm_join_le y) 1) d) hC.le

def shiftedField (A : WightmanTheory H L) (h : A.W2) (l : L.carrier)
    (m : YangMills.TestFunction) (v : A.fields.domain) (y : ℝ × Space) :=
  A.fields.field l m (moved A h (-join y) v)

lemma shifted_cont (A : WightmanTheory H L) (h : A.Axioms) (hl : FixedLabels A)
    (l : L.carrier) (m : YangMills.TestFunction) (v : A.fields.domain) :
    Continuous (fun y => (shiftedField A h.w2 l m v y).val) := by
  have he (y : ℝ × Space) : (shiftedField A h.w2 l m v y).val =
      A.translations.operator (-join y) (translatedWord A [] l m v y).val := by
    simp only [translatedWord, prefixMap, LinearMap.id_apply, field_moved A h.w2 hl]
    rw [← ContinuousLinearMap.comp_apply, A.translations.add, neg_add_cancel, A.translations.identity]
    rfl
  simp_rw [he]
  exact tr_cont A continuous_join.neg (translated_cont A h.w1 [] l m v)

lemma shifted_int (μ : ℝ) (f : 𝓢(ℝ, ℝ)) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (A : WightmanTheory H L) (h : A.Axioms) (hl : FixedLabels A)
    (l : L.carrier) (m : YangMills.TestFunction) (v : A.fields.domain) :
    Integrable (fun y => kernelTest μ f g y • (shiftedField A h.w2 l m v y).val) := by
  apply (translated_int μ f hg hc A h.w1 [] l m v).norm.mono'
    ((kernel_continuous μ f hg hc).aestronglyMeasurable.smul
      (shifted_cont A h hl l m v).aestronglyMeasurable)
  filter_upwards with y
  change ‖kernelTest μ f g y • (shiftedField A h.w2 l m v y).val‖ ≤ _
  simp only [norm_smul, translatedWord, prefixMap, LinearMap.id_apply, field_moved A h.w2 hl,
    A.translations.unitary, shiftedField, le_refl]

lemma twist_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Y : ℝ × Space → E}
    (hi : Integrable Y) (p : Spacetime) : Integrable (fun y => phase p y • Y y) :=
  hi.norm.mono' ((phase_cont p).aestronglyMeasurable.smul hi.aestronglyMeasurable)
    (ae_of_all _ fun y => by rw [norm_smul, phase_norm, one_mul])

end StressGap
