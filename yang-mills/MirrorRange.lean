import MirrorDeriv

/-! A reflected plaquette and its copy each take values in [0,2].
Their means may be different under the tilted law. -/
noncomputable section
namespace Mirror
open MeasureTheory Seam

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {W A : X → ℝ} {θ : X → X} {r : X → X → Prop}

theorem cov_le_one (hp : RP μ W θ r) (hw : Continuous W) (hw' : ∀ x, 0 < W x)
    (ha : Continuous A) {F : X → ℝ} (hf : Continuous F) (hb : ∀ x, |F x - 1| ≤ 1) (s : ℝ) :
    Seam.cov μ W A (A ∘ θ) s s F (F ∘ θ) ≤ 1 := by
  let P (x : X) := W x * Real.exp (s * A x + s * A (θ x))
  let Z := tilt μ W A (A ∘ θ) s s
  let m := tiltMean μ W A (A ∘ θ) s s
  have hz : 0 < Z := tilt_pos μ hw hw' ha (ha.comp hp.cont) s s
  have hc : Continuous P := hw.mul ((continuous_const.mul ha).add
    (continuous_const.mul (ha.comp hp.cont))).rexp
  have hP (x : X) : 0 ≤ P x := (mul_pos (hw' x) (Real.exp_pos _)).le
  have h₀ (x : X) : 0 ≤ F x := by linarith only [(abs_le.mp (hb x)).1]
  have h₂ (x : X) : F x ≤ 2 := by linarith only [(abs_le.mp (hb x)).2]
  have bound {G H : X → ℝ} (hg : Continuous G) (hh : Continuous H)
      (hg' : ∀ x, 0 ≤ G x) (hh' : ∀ x, H x ≤ 2) : m (G * H) ≤ 2 * m G := by
    change (∫ x, P x * (G x * H x) ∂μ) / Z ≤ 2 * ((∫ x, P x * G x ∂μ) / Z)
    rw [← mul_div_assoc, ← integral_const_mul]
    apply div_le_div_of_nonneg_right _ hz.le
    refine integral_mono ((hc.mul (hg.mul hh)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (((hc.mul hg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _) ?_
    intro x
    dsimp only
    rw [← mul_assoc, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hh' x) (mul_nonneg (hP x) (hg' x))
  have hz₀ : 0 ≤ m (F * (F ∘ θ)) :=
    div_nonneg (integral_nonneg fun x => mul_nonneg (hP x)
      (mul_nonneg (h₀ x) (h₀ (θ x)))) hz.le
  have h₁ := bound hf (hf.comp hp.cont) h₀ (fun x => h₂ (θ x))
  have h₃ := bound (hf.comp hp.cont) hf (fun x => h₀ (θ x)) h₂
  rw [mul_comm (F ∘ θ) F] at h₃
  have hm := mul_le_mul h₁ h₃ hz₀ (hz₀.trans h₁)
  change m (F * (F ∘ θ)) - m F * m (F ∘ θ) ≤ 1
  nlinarith only [hm, sq_nonneg (m (F * (F ∘ θ)) - 2)]

end Mirror
