import SignalBounds
import SpectralLift

/-! Joint support derived from W0, W1, W2, W3, translation-invariant
labels and a single threshold for a smeared vacuum vector. -/
noncomputable section
namespace StressGap
open YangMills MeasureTheory
open scoped SchwartzMap ContDiff

variable {H : HilbertSpace} {L : FieldLabels}
    {μ a : ℝ} {f : 𝓢(ℝ, ℝ)} {g : Space → ℝ}

theorem first_term (A : WightmanTheory H L) (h : A.Axioms) (hl : FixedLabels A)
    (l : L.carrier) (m : YangMills.TestFunction) (v : A.fields.domain) (ψ : H.carrier)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : ∀ k ∈ tsupport g, ∀ x ∈ tsupport (f : ℝ → ℝ), a - ‖k‖ < μ + x ∧ μ + x < 3 * μ) :
    (∫ y, kernelTest μ f g y * inner ℂ (low A (a/2) ψ)
      (A.fields.field l (SchwartzMap.compSubConstCLM ℂ (join y) m) v).val) = 0 := by
  simp_rw [field_moved A h.w2 hl]
  have hi := shifted_int μ f hg hc A h hl l m v
  refine spectral_lift A h.w0 _ (shifted_cont A h hl l m v) hi _ ?_
  filter_upwards [ae_cone A h.w0 (low A (a/2) ψ), ae_low A ψ (a/2)] with p hp ht
  let φ (y : ℝ × Space) := kernelTest μ f g y * phase p y
  have hiφ : Integrable φ := by
    simpa only [φ, smul_eq_mul, mul_comm] using twist_int (kernel_integrable μ f hg hc) p
  have hz := spectral_zero A h.w0 (fun y => -join y) continuous_join.neg φ hiφ v.val (by
    filter_upwards [ae_cone A h.w0 v.val] with q hq
    simp only [φ, mul_assoc, phase_sub]
    exact kernel_excludes hg hc hs (p-q) (.inl (cone_difference p q hp hq ht)))
  have htφ : Integrable (fun y => φ y • (shiftedField A h.w2 l m v y).val) := by
    simp only [φ, mul_comm (kernelTest _ _ _ _) (phase _ _), mul_smul]
    exact twist_int hi p
  exact field_integral_zero A h.w1 [(l,m)] (fun y => moved A h.w2 (-join y) v) φ
    (orbit_integrable A _ continuous_join.neg φ hiφ v.val) htφ hz

theorem second_term (A : WightmanTheory H L) (h : A.Axioms) (hl : FixedLabels A)
    (l : L.carrier) (m : YangMills.TestFunction) (w : Word L) (ψ : H.carrier)
    (ha : 0 < a)
    (hv : low A (3 * μ) (A.fields.field l m A.fields.vacuum).val = 0)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : ∀ k ∈ tsupport g, ∀ x ∈ tsupport (f : ℝ → ℝ), a - ‖k‖ < μ + x ∧ μ + x < 3 * μ) :
    (∫ y, kernelTest μ f g y * inner ℂ ψ (translatedWord A w l m A.fields.vacuum y).val) = 0 := by
  let v := (A.fields.field l m A.fields.vacuum).val
  have he : ∀ᵐ p ∂A.energyMomentum.diagonal v, p ∉ Spectral.band (3*μ) := by
    have hz := (Spectral.proj_iff (November.energy A.energyMomentum) v
      (Spectral.band_meas (3 * μ))).mp hv
    exact ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hz)
  have hz := spectral_zero A h.w0 join continuous_join _ (kernel_integrable μ f hg hc) v (by
    filter_upwards [he, ae_cone A h.w0 v] with p hp hcone
    apply kernel_excludes hg hc hs
    by_cases ht : 0 < YangMills.time p
    · exact .inr (le_of_not_gt (fun hb => hp ⟨ht,hb⟩))
    · exact .inl (by linarith))
  have h0 : (∫ y, kernelTest μ f g y •
      (A.fields.field l (SchwartzMap.compSubConstCLM ℂ (join y) m) A.fields.vacuum).val) = 0 := by
    simp_rw [field_vacuum A h.w2 hl]
    exact hz
  have hi := translated_int μ f hg hc A h.w1 w l m A.fields.vacuum
  have hw := field_integral_zero A h.w1 w
    (fun y => A.fields.field l (SchwartzMap.compSubConstCLM ℂ (join y) m) A.fields.vacuum)
    (kernelTest μ f g) (translated_int μ f hg hc A h.w1 [] l m A.fields.vacuum) hi h0
  have eq := (innerSL ℂ ψ).integral_comp_comm hi
  rw [show (∫ y, kernelTest μ f g y • (translatedWord A w l m A.fields.vacuum y).val) = 0
    from hw, map_zero] at eq
  simpa only [innerSL_apply_apply, inner_smul_right] using eq

theorem signal_spectrum (A : WightmanTheory H L) (h : A.Axioms) (hl : FixedLabels A)
    (l : L.carrier) (m : YangMills.TestFunction) (hm : HasCompactSupport ⇑m)
    (ha : 0 < a)
    (hv : low A (3*μ) (A.fields.field l m A.fields.vacuum).val = 0)
    (ψ : H.carrier) (w : Word L) (hw : Local w) :
    JointSupport (signal A (low A (a/2) ψ) w l m) μ a := by
  intro f _ g hg hc hs
  let u := low A (a/2) ψ
  rw [← kernel_identity μ f hg hc (signal_causal A h u w hw l m hm)]
  have hi (w' : Word L) (v : A.fields.domain) :
      Integrable (fun y => kernelTest μ f g y * inner ℂ u (translatedWord A w' l m v y).val) := by
    simpa only [inner_smul_right] using
      (translated_int μ f hg hc A h.w1 w' l m v).const_inner (𝕜 := ℂ) u
  simp only [signal, comm, inner_sub_right, mul_sub]
  refine (integral_sub (hi [] (A.fields.vector w)) (hi w A.fields.vacuum)).trans ?_
  exact sub_eq_zero.mpr ((first_term A h hl l m (A.fields.vector w) ψ hg hc hs).trans
    (second_term A h hl l m w u ha hv hg hc hs).symm)

end StressGap
