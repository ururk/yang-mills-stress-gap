import CutForm

/-!
The weighted average over the positive interior is a continuous boundary
observable. Its Wilson norm square equals the original reflection form,
and the residual is orthogonal to all continuous boundary observables.
-/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson MeasureTheory
open scoped Classical

variable {g : GaugeGroup} {l : ℕ+}

def Boundary (X : Configuration g l → ℂ) : Prop :=
  Half X ∧ ∀ U, X (timeMirrorLinks U) = X U

lemma avg_boundary (μ : Measure g.image) (hl : Even l.val)
    {F : Configuration g l → ℂ} (hF : Half F) : Boundary (avg μ F) := by
  refine ⟨?_, avg_fixed μ hl hF⟩
  intro U V h
  apply integral_congr_ae
  filter_upwards with Z
  apply hF
  intro e he
  by_cases hp : pos e <;> simp [splice, hp, h e he]

lemma Boundary.splice_eq {X : Configuration g l → ℂ} (h : Boundary X)
    (U V : Configuration g l) : X (splice pos U V) = X U := by
  rw [← h.2 (splice pos U V), mirror_splice h.1, h.2]

private lemma avg_ne_zero (μ : Measure g.image) [IsProbabilityMeasure μ]
    {w : Configuration g l → ℝ} (hw : Continuous w) (hp : ∀ U, 0 < w U)
    (U : Configuration g l) : avg μ (fun V => (w V : ℂ)) U ≠ 0 := by
  have hc : Continuous (fun V => w (splice pos U V)) :=
    hw.comp ((splice_continuous pos).comp (continuous_const.prodMk continuous_id))
  have hpos : 0 < ∫ V, w (splice pos U V) ∂prior g l μ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => (hp _).le)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp [Function.support, (hp _).ne']
  unfold avg
  rw [integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma form_boundary (μ : Measure g.image) (β : ℝ)
    {X : Configuration g l → ℂ} (hX : Boundary X) :
    form μ β X X = ∫ U, ‖X U‖^2 ∂wilsonLaw g l β μ := by
  have he (z : ℂ) : star z * z = (↑(‖z‖^2) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (mul_comm _ _).trans (Complex.mul_conj _)
  unfold form
  simp_rw [hX.2, he]
  rw [integral_complex_ofReal, Complex.ofReal_re]

theorem projection (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hl : Even l.val) (β : ℝ) :
    ∃ P : (Configuration g l → ℂ) → Configuration g l → ℂ, ∀ F, Continuous F → Half F →
      Continuous (P F) ∧ Boundary (P F) ∧
      (∀ X, Continuous X → Boundary X →
        (∫ U, star (X U) * F U ∂wilsonLaw g l β μ) =
          ∫ U, star (X U) * P F U ∂wilsonLaw g l β μ) ∧
      form μ β F F = (∫ U, ‖P F U‖^2 ∂wilsonLaw g l β μ) := by
  obtain ⟨w, cw, hw, hp, gram⟩ := wilson_gram μ hl β
  let W := fun V => (w V : ℂ)
  let a := avg μ W
  let b := fun F : Configuration g l → ℂ => avg μ (fun V => W V * F V)
  let P := fun (F : Configuration g l → ℂ) U => b F U / a U
  have cW : Continuous W := Complex.continuous_ofReal.comp cw
  have hW : Half W := fun U V h => congrArg Complex.ofReal (hw U V h)
  have ha : Boundary a := avg_boundary μ hl hW
  have hn : ∀ U, a U ≠ 0 := avg_ne_zero μ cw hp
  refine ⟨P, ?_⟩
  intro F hf hF
  have hb : Boundary (b F) := avg_boundary μ hl
    (show Half (fun V => W V * F V) from
      fun U V h => congrArg₂ (· * ·) (hW U V h) (hF U V h))
  have cp : Continuous (P F) :=
    (avg_continuous μ (cW.mul hf)).div (avg_continuous μ cW) hn
  have hP : Boundary (P F) :=
    ⟨fun U V h => congrArg₂ (· / ·) (hb.1 U V h) (ha.1 U V h),
     fun U => congrArg₂ (· / ·) (hb.2 U) (ha.2 U)⟩
  have hproj : avg μ (fun V => (w V : ℂ) * P F V) =
      avg μ (fun V => (w V : ℂ) * F V) := by
    funext U
    change (∫ V, W (splice pos U V) * P F (splice pos U V) ∂prior g l μ) = b F U
    simp_rw [hP.splice_eq]
    rw [integral_mul_const]
    exact mul_div_cancel₀ (b F U) (hn U)
  refine ⟨cp, hP, ?_, ?_⟩
  · intro X hx hX
    have h1 := gram X F hx hf hX.1 hF
    have h2 := gram X (P F) hx cp hX.1 hP.1
    rw [hproj] at h2
    simp_rw [hX.2] at h1 h2
    exact h1.trans h2.symm
  · have h := gram (P F) (P F) cp cp hP.1 hP.1
    rw [hproj] at h
    exact (congrArg Complex.re ((gram F F hf hf hF hF).trans h.symm)).trans
      (form_boundary μ β hP)

end WilsonCut
