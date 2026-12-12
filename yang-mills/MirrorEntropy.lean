import MirrorBase

/-! A local perturbation forces energy into the Gibbs measure. The tangent
bound for the exponential turns this into a difference of log normalizers. -/

noncomputable section
namespace Mirror
open MeasureTheory

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {E S : X → ℝ}

theorem perturbed {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} {β : ℝ}
    (hT : MeasurePreserving T μ μ) (hβ : 0 < β) (hE : Continuous E) (hS : Continuous S)
    (hn : ∀ x, 0 ≤ S x) (he : ∀ x, E (T x) - E x = S (T x) - S x)
    (hm : ∀ x, β*S x < 1/256 → 1/256 ≤ β*S (T x) ∧ β*S (T x) ≤ 1) :
    (∫ x, Real.exp (-β * E x) ∂μ) ≤
      256 * (1 + Real.exp 1) * ∫ x, Real.exp (-β * E x) * (β * S x) ∂μ := by
  let W (x : X) := Real.exp (-β * E x)
  let F (x : X) := W x * (β * S x)
  have hw : Continuous W := (continuous_const.mul hE).rexp
  have hf : Continuous F := hw.mul (continuous_const.mul hS)
  have iw : Integrable W μ := hw.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have ih : Integrable F μ := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have it : Integrable (fun x => F (T x)) μ := hT.integrable_comp_of_integrable ih
  have hpos (x : X) : 0 ≤ F x := mul_nonneg (Real.exp_pos _).le (mul_nonneg hβ.le (hn x))
  have hcost (x : X) (hx : 1/256 ≤ β * S x) : W x ≤ 256 * F x := by
    unfold F
    linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ W x from (Real.exp_pos _).le)]
  have point (x : X) : W x ≤ 256 * (F x + Real.exp 1 * F (T x)) := by
    by_cases hx : β * S x < 1/256
    · obtain ⟨hl, hu⟩ := hm x hx
      have he' : W x ≤ Real.exp 1 * W (T x) := by
        unfold W
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [hu, mul_nonneg hβ.le (hn x), congrArg (β * ·) (he x)]
      exact he'.trans (by linarith only [hpos x,
        mul_le_mul_of_nonneg_left (hcost (T x) hl) (Real.exp_pos 1).le])
    exact (hcost x (le_of_not_gt hx)).trans (by
      linarith only [mul_nonneg (Real.exp_pos 1).le (hpos (T x))])
  have hm' := integral_map (μ := μ) hT.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hT.map_eq] at hm'
  have hb : (∫ x, W x ∂μ) ≤ ∫ x, 256 * (F x + Real.exp 1 * F (T x)) ∂μ :=
    integral_mono iw ((ih.add (it.const_mul (Real.exp 1))).const_mul 256) point
  rw [integral_const_mul, integral_add ih (it.const_mul _), integral_const_mul, ← hm'] at hb
  change (∫ x, W x ∂μ) ≤ 256 * (1 + Real.exp 1) * ∫ x, F x ∂μ
  linarith only [hb]

theorem entropy (μ : Measure X) [IsProbabilityMeasure μ] (hE : Continuous E) (β : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    c * (∫ x, Real.exp (-β * E x) * (β * E x) ∂μ) / (∫ x, Real.exp (-β * E x) ∂μ) ≤
      Real.log (∫ x, Real.exp (-(β-c*β) * E x) ∂μ) -
        Real.log (∫ x, Real.exp (-β * E x) ∂μ) := by
  rcases hc.eq_or_lt with rfl|_
  · simp
  let W (t : ℝ) (x : X) := Real.exp (-t * E x)
  let Z (t : ℝ) := ∫ x, W t x ∂μ
  let F (x : X) := W β x * (β * E x)
  let u := β-c*β
  let r := Real.log (Z u) - Real.log (Z β)
  have hw (t : ℝ) : Continuous (W t) := (continuous_const.mul hE).rexp
  have iw (t : ℝ) : Integrable (W t) μ := (hw t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have ih : Integrable F μ := ((hw β).mul (continuous_const.mul hE)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hz (t : ℝ) : 0 < Z t := by
    unfold Z
    rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) (iw t)]
    simp [Function.support, (Real.exp_pos _).ne']
  have hr : Real.exp (-r) * Z u = Z β := by
    rw [show -r = Real.log (Z β) - Real.log (Z u) by unfold r; ring, Real.exp_sub,
      Real.exp_log (hz β), Real.exp_log (hz u), div_mul_cancel₀ _ (hz u).ne']
  have point (x : X) : c * F x + (1-r)*W β x ≤ Real.exp (-r) * W u x := by
    calc
      _ = W β x * ((c * (β * E x) - r) + 1) := by unfold F; ring
      _ ≤ W β x * Real.exp (c * (β * E x) - r) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by
        unfold W u
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have hb : (∫ x, c * F x + (1-r)*W β x ∂μ) ≤ ∫ x, Real.exp (-r) * W u x ∂μ :=
    integral_mono ((ih.const_mul _).add ((iw β).const_mul _)) ((iw u).const_mul _) point
  rw [integral_add (ih.const_mul _) ((iw β).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at hb
  change c * (∫ x, F x ∂μ) + (1-r) * Z β ≤ Real.exp (-r) * Z u at hb
  change c * (∫ x, F x ∂μ) / Z β ≤ r
  rw [div_le_iff₀ (hz β)]
  linarith only [hb,hr]

end Mirror
