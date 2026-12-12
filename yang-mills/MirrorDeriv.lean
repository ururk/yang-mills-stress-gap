import MirrorBase
import SeamTilt

/-! Differentiation and centering of the normalized exponential curve
in the real reflection form. -/
noncomputable section
namespace Mirror
open MeasureTheory Seam

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {W A : X → ℝ} {θ : X → X} {r : X → X → Prop}

private theorem sub_moment {P F G : X → ℝ} (μ : Measure X) [IsProbabilityMeasure μ]
    (hp : Continuous P) (hf : Continuous F) (hg : Continuous G) (c : ℝ) :
    (∫ x, P x * (F x * (G x - c)) ∂μ) =
      (∫ x, P x * (F x * G x) ∂μ) - c * (∫ x, P x * F x ∂μ) := by
  rw [← integral_const_mul, ← integral_sub]
  · exact integral_congr_ae (ae_of_all _ fun x => by ring)
  · exact (hp.mul (hf.mul hg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((hp.mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _

/-- Centering the two factors produces a covariance in the doubly tilted law. -/
theorem centered_cov (hp : RP μ W θ r) (hw : Continuous W) (hw' : ∀ x, 0 < W x)
    (ha : Continuous A) {F G : X → ℝ} (hf : Continuous F) (hg : Continuous G) (s : ℝ) :
    form μ W θ (centered μ W θ A s F) (centered μ W θ A s G) =
      cov μ W A (A ∘ θ) s s F (G ∘ θ) := by
  let Z := tilt μ W A (A ∘ θ) s s
  let P (x : X) := W x * Real.exp (s * A x + s * A (θ x))
  let m := tiltMean μ W A (A ∘ θ) s s
  have hz : 0 < Z := tilt_pos μ hw hw' ha (ha.comp hp.cont) s s
  have hθ := hp.cont
  have hc : Continuous P := by unfold P; fun_prop
  have hzero : (∫ x, P x * (F x - m F) ∂μ) = 0 := by
    have he := sub_moment μ hc (continuous_const : Continuous (fun _ : X => (1:ℝ))) hf (m F)
    simp only [one_mul, mul_one] at he
    rw [he, sub_eq_zero]
    exact (div_eq_iff hz.ne').mp (show (∫ x, P x * F x ∂μ) / Z = m F from rfl)
  have hprod (x : X) : unitVec μ W θ A s x * unitVec μ W θ A s (θ x) =
      Real.exp (s * A x + s * A (θ x)) / Z := by
    unfold unitVec
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt hz.le, Real.exp_add]
  calc
    _ = (∫ x, P x * ((F x - m F) * (G (θ x) - m G)) ∂μ) / Z := by
      rw [form, ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change W x * (((F x - m F) * unitVec μ W θ A s x) *
        ((G (θ x) - m G) * unitVec μ W θ A s (θ x))) = _
      rw [mul_mul_mul_comm (F x - m F), hprod]
      unfold P
      ring
    _ = _ := by
      have hm := sub_moment μ hc (hf.sub (continuous_const (y := m F))) (hg.comp hθ) (m G)
      simp only [Pi.sub_apply, Function.comp_apply] at hm
      rw [hm, hzero, mul_zero, sub_zero]
      have he := sub_moment μ hc (hg.comp hθ) hf (m F)
      simp only [Function.comp_apply, mul_comm (G (θ _))] at he
      rw [he, sub_div, mul_div_assoc]
      rfl

theorem centered_norm (hp : RP μ W θ r) (hw : Continuous W) (hw' : ∀ x, 0 < W x)
    (ha : Continuous A) (s : ℝ) :
    form μ W θ (centered μ W θ A s A) (centered μ W θ A s A) =
      mixed μ W A (A ∘ θ) s s := by
  exact centered_cov hp hw hw' ha ha ha s

private theorem tilt_deriv (hp : RP μ W θ r) (hw : Continuous W) (hw' : ∀ x, 0 < W x)
    (ha : Continuous A) (hl : Local r A) (s : ℝ) :
    HasDerivAt (fun t => tilt μ W A (A ∘ θ) t t)
      (2 * tiltMean μ W A (A ∘ θ) s s A * tilt μ W A (A ∘ θ) s s) s := by
  let P (x : X) := W x * Real.exp (s * A x + s * A (θ x))
  have hθ := hp.cont
  have hP : Continuous P := by unfold P; fun_prop
  let E (x : X) := Real.exp (s * A x)
  have hE : Continuous E := by unfold E; fun_prop
  have hL : Local r E := by
    intro x y h
    unfold E
    rw [hl x y h]
  have hL' : Local r (E * A) := by
    intro x y h
    simp only [Pi.mul_apply, hL x y h, hl x y h]
  have he : (∫ x, P x * A (θ x) ∂μ) = (∫ x, P x * A x ∂μ) := by
    have h := hp.symm hE (hE.mul ha) hL hL'
    simpa only [form, Pi.mul_apply, E, P, Real.exp_add, mul_assoc,
      mul_comm (A _) (Real.exp _)] using h
  have hsum : (∫ x, P x * (A x + A (θ x)) ∂μ) = 2 * (∫ x, P x * A x ∂μ) := by
    simp only [mul_add]
    rw [integral_add, he, two_mul]
    · exact (hP.mul ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (hP.mul (ha.comp hθ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hd := moment_deriv μ hw (ha.add (ha.comp hθ))
    (continuous_const : Continuous (fun _ : X => (0:ℝ)))
    (continuous_const : Continuous (fun _ : X => (1:ℝ))) s
  simp only [Pi.add_apply, Function.comp_apply, add_zero, mul_one, one_mul,
    mul_add _ (A _) (A (θ _))] at hd
  have hz := tilt_pos μ hw hw' ha (ha.comp hθ) s s
  unfold tiltMean
  rw [mul_assoc, div_mul_cancel₀ _ hz.ne']
  convert! hd using 1
  simpa only [P, Function.comp_apply, mul_add] using hsum.symm

/-- The derivative of every fixed pairing is the pairing with the centered
vector. Symmetry makes the two derivatives of the normalizer equal. -/
theorem unitVec_deriv (hp : RP μ W θ r) (hw : Continuous W) (hw' : ∀ x, 0 < W x)
    (ha : Continuous A) (hl : Local r A) {F : X → ℝ} (hf : Continuous F) (s : ℝ) :
    HasDerivAt (fun t => form μ W θ (unitVec μ W θ A t) F)
      (form μ W θ (centered μ W θ A s A) F) s := by
  let Z (t : ℝ) := tilt μ W A (A ∘ θ) t t
  let P (t : ℝ) (x : X) := W x * Real.exp (t * A x)
  let m := tiltMean μ W A (A ∘ θ) s s A
  have hP : Continuous (P s) := by unfold P; fun_prop
  have hz : 0 < Z s := tilt_pos μ hw hw' ha (ha.comp hp.cont) s s
  have hs := Real.sqrt_pos_of_pos hz
  have hnorm : HasDerivAt (fun t => √(Z t)) (m * √(Z s)) s := by
    convert! (tilt_deriv hp hw hw' ha hl s).sqrt hz.ne' using 1
    change m * √(Z s) = 2 * m * Z s / (2 * √(Z s))
    apply (eq_div_iff (mul_pos two_pos hs).ne').mpr
    calc
      _ = 2 * m * (√(Z s))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hz.le]
  have hv : (fun t => form μ W θ (unitVec μ W θ A t) F) =
      fun t => (∫ x, P t x * F (θ x) ∂μ) / √(Z t) := by
    funext t
    rw [form, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold unitVec Z P
    ring
  have hc : form μ W θ (centered μ W θ A s A) F =
      ((∫ x, P s x * (F (θ x) * A x) ∂μ) - m * (∫ x, P s x * F (θ x) ∂μ)) / √(Z s) := by
    have he := sub_moment μ hP (hf.comp hp.cont) ha m
    simp only [Function.comp_apply] at he
    rw [form, ← he, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold centered unitVec Z P m
    ring
  have hd := moment_deriv μ hw ha
    (continuous_const : Continuous (fun _ : X => (0:ℝ))) (hf.comp hp.cont) s
  simp only [add_zero, Function.comp_apply] at hd
  rw [hv, hc]
  convert! hd.div hnorm hs.ne' using 1
  unfold P
  field_simp

/-- Continuity along the diagonal family of tilts. -/
theorem cov_cont (hp : RP μ W θ r) (hw : Continuous W) (hw' : ∀ x, 0 < W x)
    (ha : Continuous A) {F G : X → ℝ} (hf : Continuous F) (hg : Continuous G) :
    Continuous (fun s : ℝ => cov μ W A (A ∘ θ) s s F G) := by
  let P (s : ℝ) (x : X) := W x * Real.exp (s * A x + s * A (θ x))
  have hθ := hp.cont
  have hP : Continuous (Function.uncurry P) := by unfold Function.uncurry P; fun_prop
  have hz := continuous_parametric_integral_of_continuous (μ := μ) hP isCompact_univ
  rw [Measure.restrict_univ] at hz
  have hm {H : X → ℝ} (hh : Continuous H) :
      Continuous (fun s : ℝ => tiltMean μ W A (A ∘ θ) s s H) := by
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun s x => P s x * H x) (hP.mul (hh.comp continuous_snd)) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc.div hz fun s => (tilt_pos μ hw hw' ha (ha.comp hθ) s s).ne'
  exact (hm (hf.mul hg)).sub ((hm hf).mul (hm hg))

end Mirror
