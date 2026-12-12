import CutAction
import CutHaar
import CutAverage

/-! Site reflection positivity on the original finite periodic Wilson cube.
The argument uses the two fixed spatial slices, so the circumference is even.
It requires no expansion of the plaquette Boltzmann factor. -/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson MeasureTheory
open scoped ComplexConjugate
variable {g : GaugeGroup} {l : ℕ+}

lemma avg_conj (μ : Measure g.image) (F : Configuration g l → ℂ)
    (U : Configuration g l) : avg μ (fun V => star (F V)) U = star (avg μ F U) :=
  integral_conj

theorem haar_gram (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hl : Even l.val) {F G : Configuration g l → ℂ}
    (hf : Continuous F) (hg : Continuous G) (hF : Half F) (hG : Half G) :
    (∫ U, star (F (timeMirrorLinks U)) * G U ∂prior g l μ) =
      ∫ U, star (avg μ F U) * avg μ G U ∂prior g l μ := by
  let R : Configuration g l → Configuration g l := timeMirrorLinks
  have hR := mirror_continuous g l
  have ha := avg_continuous μ hg
  have h1 := average_left μ hg (G := fun U => star (F (R U))) (hf.comp hR).star
    (fun U V => congrArg star (mirror_splice hF U V))
  have h2 := mapped (mirror_mp (l := l) μ)
    (F := fun U => avg μ G U * star (F (R U))) (ha.mul (hf.comp hR).star)
  have h3 := average_left μ (F := fun U => star (F U)) hf.star ha (avg_splice μ G)
  simp only [R, avg_fixed μ hl hG, show ∀ U : Configuration g l, timeMirrorLinks (timeMirrorLinks U) = U from mirrorLinks_involutive g l] at h2
  simp_rw [avg_conj] at h3
  calc
    _ = ∫ U, G U * star (F (R U)) ∂prior g l μ := by
      apply integral_congr_ae
      filter_upwards with U
      exact mul_comm _ _
    _ = ∫ U, avg μ G U * star (F (R U)) ∂prior g l μ := h1
    _ = ∫ U, avg μ G U * star (F U) ∂prior g l μ := h2.symm
    _ = ∫ U, star (F U) * avg μ G U ∂prior g l μ := by
      apply integral_congr_ae
      filter_upwards with U
      exact mul_comm _ _
    _ = _ := h3

/-- Both the boundary average and the normalization use the original
product Haar probability. The half density carries half of each boundary
plaquette contribution. -/
theorem wilson_gram (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hl : Even l.val) (β : ℝ) :
    ∃ w : Configuration g l → ℝ, Continuous w ∧ Half w ∧ (∀ U, 0 < w U) ∧
      ∀ F G : Configuration g l → ℂ, Continuous F → Continuous G → Half F → Half G →
        (∫ U, star (F (timeMirrorLinks U)) * G U ∂wilsonLaw g l β μ) =
          (∫ U, star (avg μ (fun V => (w V : ℂ) * F V) U) *
            avg μ (fun V => (w V : ℂ) * G V) U ∂prior g l μ) /
          ((∫ U, Real.exp (-β * wilsonEnergy U) ∂prior g l μ : ℝ) : ℂ) := by
  obtain ⟨H,hH,hhalf,hE⟩ := split_energy g hl
  let w := fun U => Real.exp (-β * H U)
  have hc : Continuous w := (continuous_const.mul hH).rexp
  have hw : Half w := fun U V h => by unfold w; rw [hhalf U V h]
  refine ⟨w,hc,hw,fun _ => Real.exp_pos _,?_⟩
  intro F G hf hg hF hG
  have hwm (A : Configuration g l → ℂ) (hA : Half A) : Half (fun V => (w V : ℂ) * A V) := by
    intro U V h
    dsimp only
    rw [hw U V h,hA U V h]
  have h := haar_gram μ hl ((Complex.continuous_ofReal.comp hc).mul hf)
    ((Complex.continuous_ofReal.comp hc).mul hg) (hwm F hF) (hwm G hG)
  rw [wilson_integral]
  refine congrArg (fun z : ℂ => z / _) (Eq.trans ?_ h)
  apply integral_congr_ae
  filter_upwards with U
  change (Real.exp (-β * wilsonEnergy U) : ℂ) * (star (F (timeMirrorLinks U)) * G U) =
    star ((w (timeMirrorLinks U) : ℂ) * F (timeMirrorLinks U)) * ((w U : ℂ) * G U)
  rw [hE, mul_add, Real.exp_add, Complex.ofReal_mul,star_mul']
  simp only [w, Complex.star_def, Complex.conj_ofReal]
  ring

theorem reflection_positive (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hl : Even l.val) (β : ℝ) {F : Configuration g l → ℂ} (hf : Continuous F) (hF : Half F) :
    0 ≤ (∫ U, star (F (timeMirrorLinks U)) * F U ∂wilsonLaw g l β μ).re := by
  obtain ⟨w,_,_,_,h⟩ := wilson_gram μ hl β
  let A := avg μ (fun V => (w V : ℂ) * F V)
  have he (U : Configuration g l) : star (A U) * A U = (Complex.normSq (A U) : ℂ) :=
    (mul_comm _ _).trans (Complex.mul_conj _)
  rw [h F F hf hf hF hF]
  change 0 ≤ ((∫ U, star (A U) * A U ∂prior g l μ) / _ : ℂ).re
  simp_rw [he]
  rw [integral_complex_ofReal,← Complex.ofReal_div,Complex.ofReal_re]
  exact div_nonneg (integral_nonneg fun _ => Complex.normSq_nonneg _) (partition_pos g l β μ).le

end WilsonCut
