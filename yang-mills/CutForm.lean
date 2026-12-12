import CutPositive

/-!
The real reflection form for the finite periodic Wilson measure.
-/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson MeasureTheory
open scoped ComplexConjugate
variable {g : GaugeGroup} {l : ℕ+}

theorem wilson_probability (g : GaugeGroup) (l : ℕ+) (β : ℝ) (μ : Measure g.image)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (wilsonLaw g l β μ) := by
  have h := wilson_integral g l β μ (fun _ => 1)
  have hn := Complex.ofReal_ne_zero.mpr (partition_pos g l β μ).ne'
  simp only [integral_const, Complex.real_smul, mul_one, integral_complex_ofReal, div_self hn] at h
  exact isProbabilityMeasure_iff_real.mpr (Complex.ofReal_eq_one.mp h)

def form (μ : Measure g.image) (β : ℝ) (F G : Configuration g l → ℂ) : ℝ :=
  (∫ U, star (F (timeMirrorLinks U)) * G U ∂wilsonLaw g l β μ).re

theorem sub_form (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)
    {F G X Y : Configuration g l → ℂ} (hf : Continuous F) (hg : Continuous G)
    (hx : Continuous X) (hy : Continuous Y) :
    form μ β (F-G) (X-Y) =
      (form μ β F X - form μ β F Y) - (form μ β G X - form μ β G Y) := by
  let _ := wilson_probability g l β μ
  have hi {A B : Configuration g l → ℂ} (ha : Continuous A) (hb : Continuous B) :
      Integrable (fun U => star (A (timeMirrorLinks U)) * B U) (wilsonLaw g l β μ) :=
    ((ha.comp (mirror_continuous g l)).star.mul hb).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold form
  simp only [Pi.sub_apply, star_sub, sub_mul]
  rw [integral_sub (hi (B := fun U => X U - Y U) hf (hx.sub hy))
    (hi (B := fun U => X U - Y U) hg (hx.sub hy))]
  simp only [mul_sub, integral_sub (hi hf hx) (hi hf hy),
    integral_sub (hi hg hx) (hi hg hy), Complex.sub_re]

private lemma real_gram_flip {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (A B : Ω → ℂ) :
    (∫ x, star (A x) * B x ∂ν).re = (∫ x, star (B x) * A x ∂ν).re := by
  rw [← Complex.conj_re (∫ x, star (B x) * A x ∂ν), ← integral_conj]
  refine congrArg Complex.re (integral_congr_ae ?_)
  filter_upwards with x
  simp [mul_comm]

theorem form_symm (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hl : Even l.val) (β : ℝ) {F G : Configuration g l → ℂ}
    (hf : Continuous F) (hg : Continuous G) (hF : Half F) (hG : Half G) :
    form μ β F G = form μ β G F := by
  obtain ⟨w, _, _, _, he⟩ := wilson_gram μ hl β
  unfold form
  rw [he F G hf hg hF hG, he G F hg hf hG hF, Complex.div_ofReal_re,
    Complex.div_ofReal_re, real_gram_flip]

lemma form_smul_left (μ : Measure g.image) (β x : ℝ) (F G : Configuration g l → ℂ) :
    form μ β ((x : ℂ) • F) G = x * form μ β F G := by
  unfold form
  simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
    mul_assoc, integral_const_mul, Complex.re_ofReal_mul]

theorem form_cs (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hl : Even l.val) (β : ℝ) {F G : Configuration g l → ℂ}
    (hf : Continuous F) (hg : Continuous G) (hF : Half F) (hG : Half G) :
    form μ β F G ^ 2 ≤ form μ β F F * form μ β G G := by
  have hquad (x : ℝ) :
      0 ≤ form μ β F F * (x*x) + (-2 * form μ β F G) * x + form μ β G G := by
    let A := (x : ℂ) • F
    have ha : Continuous A := continuous_const.smul hf
    have hA : Half A := fun U V h => congrArg (fun z : ℂ => (x : ℂ) • z) (hF U V h)
    have hdiff : Half (A-G) := fun U V h => congrArg₂ (· - ·) (hA U V h) (hG U V h)
    have hp : 0 ≤ form μ β (A-G) (A-G) := reflection_positive μ hl β (ha.sub hg) hdiff
    have hscale (H : Configuration g l → ℂ) : form μ β A H = x * form μ β F H :=
      form_smul_left μ β x F H
    rw [sub_form μ β ha hg ha hg, form_symm μ hl β hg ha hG hA,
      hscale A, hscale G, form_symm μ hl β hf ha hF hA, hscale F] at hp
    linarith only [hp]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  linarith only [hd]

end WilsonCut
