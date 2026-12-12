import MirrorChord

/-! The log partition difference is exactly minus twice the log
of the normalized endpoint overlap. -/
noncomputable section
namespace Mirror
open MeasureTheory Seam Real

theorem logarithmic_bound {x D : ℝ} (hx : 0 < x) (hd : 2 - 2*x ≤ D) (hu : D < 2) :
    -2 * log x ≤ 2*D/(2-D) := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  refine le_trans (b := 2 * (x⁻¹ - 1)) (by linarith) ?_
  rw [le_div_iff₀ (by linarith)]
  field_simp
  linarith

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {W : X → ℝ} {θ : X → X}
    {r : X → X → Prop} {A : X → ℝ}

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem overlap (μ : Measure X) (W : X → ℝ) (θ : X → X) (A : X → ℝ) (s t : ℝ) :
    let Z := tilt μ W A (A ∘ θ)
    form μ W θ (unitVec μ W θ A s) (unitVec μ W θ A t) =
      Z s t / (√(Z s s) * √(Z t t)) := by
  dsimp only
  unfold form unitVec
  rw [show tilt μ W A (A ∘ θ) s t = ∫ x, W x * Real.exp (s * A x + t * A (θ x)) ∂μ from rfl,
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.exp_add, div_mul_div_comm, ← mul_div_assoc]

theorem log_overlap (hp : RP μ W θ r) (hw : Continuous W) (hw' : ∀ x, 0 < W x)
    (ha : Continuous A) (s t : ℝ) :
    let Z := tilt μ W A (A ∘ θ)
    log (form μ W θ (unitVec μ W θ A s) (unitVec μ W θ A t)) =
      log (Z s t) - (log (Z s s) + log (Z t t))/2 := by
  have h := tilt_pos μ hw hw' ha (ha.comp hp.cont)
  dsimp only
  rw [overlap,log_div (h s t).ne' (mul_pos (sqrt_pos.mpr (h s s)) (sqrt_pos.mpr (h t t))).ne',
    log_mul (sqrt_pos.mpr (h s s)).ne' (sqrt_pos.mpr (h t t)).ne',
    log_sqrt (h s s).le,log_sqrt (h t t).le]
  ring

theorem log_path (hp : RP μ W θ r) (hw : Continuous W) (hw' : ∀ x, 0 < W x)
    (ha : Continuous A) (hl : Local r A) {q : ℝ → ℝ} (hq : Continuous q)
    (hb : ∀ s ∈ Set.Ioo (0:ℝ) 1, mixed μ W A (A ∘ θ) s s ≤ q s)
    {D : ℝ} (hd : (∫ s in (0:ℝ)..1, √(q s))^2 ≤ D) (hu : D < 2) :
    let Z := tilt μ W A (A ∘ θ)
    log (Z 1 1) - log (Z 1 0) - log (Z 0 1) + log (Z 0 0) ≤ 2*D/(2-D) := by
  let v := unitVec μ W θ A
  have hc := unit_cont μ W θ ha
  have hk := unit_local μ W θ hl
  have h := tilt_pos μ hw hw' ha (ha.comp hp.cont)
  have hn (s : ℝ) : form μ W θ (v s) (v s) = 1 := by
    unfold v
    rw [overlap, mul_self_sqrt (h s s).le, div_self (h s s).ne']
  have hx : 0 < form μ W θ (v 1) (v 0) := by
    unfold v
    rw [overlap]
    exact div_pos (h 1 0) (mul_pos (sqrt_pos.mpr (h 1 1)) (sqrt_pos.mpr (h 0 0)))
  have he : form μ W θ (v 1 - v 0) (v 1 - v 0) = 2 - 2 * form μ W θ (v 1) (v 0) := by
    have e := form_difference hp hw (hc 1) (hk 1) (hc 0) (hk 0) 1
    unfold v at hn ⊢
    simp only [one_mul, hn, one_pow] at e
    convert! e using 1
    ring
  have hlb := logarithmic_bound hx (he ▸ (path_bound hp hw hw' ha hl hq hb).trans hd :
    2 - 2 * form μ W θ (v 1) (v 0) ≤ D) hu
  have h₁ := log_overlap hp hw hw' ha 1 0
  have h₂ := log_overlap hp hw hw' ha 0 1
  dsimp only at h₁ h₂ ⊢
  rw [hp.symm (hc 0) (hc 1) (hk 0) (hk 1)] at h₂
  unfold v at hlb
  linarith only [h₁,h₂,hlb]

end Mirror
