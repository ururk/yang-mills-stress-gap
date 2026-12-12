import SliceRows

/-! Information between two slices and the overlap with the product law. -/
noncomputable section
namespace Slice
open MeasureTheory

variable {X : Type} [MeasurableSpace X] (μ : Measure X) (v : X → X → ℝ)

def joint (v : X → X → ℝ) (z : X × X) := (v z.1 z.2)^2

def contrast (μ : Measure X) (v : X → X → ℝ) (z : X × X) :=
  Real.log (joint v z) - Real.log ((row μ v z.1)^2) - Real.log ((row μ v z.2)^2)

def info (μ : Measure X) (v : X → X → ℝ) :=
  ∫ z, joint v z * contrast μ v z ∂μ.prod μ

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [BorelSpace X] [IsProbabilityMeasure μ] {μ v}

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem joint_cont (hv : State μ v) : Continuous (joint v) := hv.cont.pow 2

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem joint_pos (hv : State μ v) (z : X × X) : 0 < joint v z :=
  pow_pos (hv.pos z.1 z.2) _

theorem joint_norm (hv : State μ v) : (∫ z, joint v z ∂μ.prod μ) = 1 := by
  rw [integral_prod _ (compact_int (joint_cont hv))]
  exact hv.norm

theorem definite {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {f : Y → ℝ}
    (hc : Continuous f) (hp : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) (compact_int hc)]
  simp [Function.support,(hp _).ne']

omit [TopologicalSpace.MetrizableSpace X] in
theorem row_pos (hv : State μ v) (x : X) : 0 < row μ v x :=
  Real.sqrt_pos.mpr (definite μ ((section_cont hv x).pow 2) (fun y => pow_pos (hv.pos x y) _))

theorem contrast_cont (hv : State μ v) : Continuous (contrast μ v) := by
  have hr := (row_cont hv).pow 2
  have hm := hr.log (fun x => (pow_pos (row_pos hv x) 2).ne')
  exact (((joint_cont hv).log fun z => (joint_pos hv z).ne').sub
    (hm.comp continuous_fst)).sub (hm.comp continuous_snd)

def productRoot (μ : Measure X) (v : X → X → ℝ) (z : X × X) :=
  v z.1 z.2 * row μ v z.1 * row μ v z.2

theorem root_cont (hv : State μ v) : Continuous (productRoot μ v) :=
  (hv.cont.mul ((row_cont hv).comp continuous_fst)).mul ((row_cont hv).comp continuous_snd)

theorem root_eq (hv : State μ v) :
    (∫ z, productRoot μ v z ∂μ.prod μ) = affinity μ v := by
  rw [integral_prod _ (compact_int (root_cont hv))]
  rfl

theorem affinity_pos (hv : State μ v) : 0 < affinity μ v := by
  rw [← root_eq hv]
  exact definite _ (root_cont hv) fun z =>
    mul_pos (mul_pos (hv.pos _ _) (row_pos hv _)) (row_pos hv _)

private theorem tangent {a b c A : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hA : 0 < A) :
    a^2 * (-2 * Real.log A + 2) - (2/A) * (a*b*c) ≤
      a^2 * (Real.log (a^2) - Real.log (b^2) - Real.log (c^2)) := by
  have e := Real.log_le_sub_one_of_pos (div_pos (mul_pos hb hc) (mul_pos ha hA))
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul hb.ne' hc.ne',Real.log_mul ha.ne' hA.ne'] at e
  have h := mul_le_mul_of_nonneg_left e (sq_nonneg a)
  rw [Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  field_simp at h ⊢
  linarith only [h]

theorem log_affinity (hv : State μ v) : -2 * Real.log (affinity μ v) ≤ info μ v := by
  let A := affinity μ v
  have hi := (compact_int (μ:=μ.prod μ) (joint_cont hv)).mul_const (-2 * Real.log A + 2)
  have hj := (compact_int (μ:=μ.prod μ) (root_cont hv)).const_mul (2/A)
  have h := integral_mono (hi.sub' hj)
    (compact_int ((joint_cont hv).mul (contrast_cont hv))) fun z =>
      tangent (hv.pos z.1 z.2) (row_pos hv z.1) (row_pos hv z.2) (affinity_pos hv)
  rw [integral_sub hi hj, integral_mul_const, integral_const_mul, joint_norm hv, root_eq hv] at h
  unfold A at h
  rw [div_mul_cancel₀ _ (affinity_pos hv).ne'] at h
  simp only [Pi.mul_apply] at h
  unfold info
  linarith only [h]

end Slice
