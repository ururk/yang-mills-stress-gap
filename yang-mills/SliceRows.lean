import SliceBase
import MirrorForm

/-! Elementary estimates for the row norms and the Gram kernel of a
continuous symmetric two-slice amplitude. -/
noncomputable section
namespace Slice
open MeasureTheory

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {v : X → X → ℝ}

theorem compact_int {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_cs (μ : Measure X) [IsProbabilityMeasure μ] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, (f x)^2 ∂μ) * ∫ x, (g x)^2 ∂μ := by
  apply Mirror.reflection_bound
  intro t
  have hi : Integrable (fun x => (f x)^2) μ := compact_int (hf.pow 2)
  have hj : Integrable (fun x => 2*t*(f x*g x)) μ := (compact_int (hf.mul hg)).const_mul _
  have hk : Integrable (fun x => t^2*(g x)^2) μ := (compact_int (hg.pow 2)).const_mul _
  have hij : Integrable (fun x => (f x)^2 + 2*t*(f x*g x)) μ := hi.add hj
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi hj, ← integral_add hij hk]
  apply integral_nonneg
  intro x
  simp only [Pi.zero_apply]
  nlinarith only [sq_nonneg (f x + t*g x)]

variable [TopologicalSpace.MetrizableSpace X]

theorem integral_cont {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : Y → X → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun y => ∫ x, f y x ∂μ) := by
  have hc := continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ
  rw [Measure.restrict_univ] at hc
  exact hc

omit [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem row_sq (_hv : State μ v) (x : X) :
    (row μ v x)^2 = ∫ y, (v x y)^2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

omit [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem row_norm (hv : State μ v) : (∫ x, (row μ v x)^2 ∂μ) = 1 := by
  simp_rw [row_sq hv]
  exact hv.norm

theorem row_cont (hv : State μ v) : Continuous (row μ v) :=
  (integral_cont μ (f := fun x y => (v x y)^2) (by
    simp only [sq]
    exact hv.cont.mul hv.cont)).sqrt

theorem gram_cont (hv : State μ v) : Continuous (Function.uncurry (gram μ v)) := by
  apply integral_cont μ (f := fun p : X × X => fun y => v p.1 y * v p.2 y)
  exact (hv.cont.comp (continuous_fst.fst.prodMk continuous_snd)).mul
    (hv.cont.comp (continuous_fst.snd.prodMk continuous_snd))

omit [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem section_cont (hv : State μ v) (x : X) : Continuous (v x) :=
  hv.cont.comp (continuous_const.prodMk continuous_id)

omit [TopologicalSpace.MetrizableSpace X] in
theorem gram_le (hv : State μ v) (x z : X) : gram μ v x z ≤ row μ v x * row μ v z := by
  have hm : 0 ≤ row μ v x * row μ v z := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs : (gram μ v x z)^2 ≤ (row μ v x * row μ v z)^2 := by
    rw [mul_pow, row_sq hv, row_sq hv]
    exact integral_cs μ (section_cont hv x) (section_cont hv z)
  nlinarith only [hm,hs]

def projected (μ : Measure X) (v : X → X → ℝ) (x : X) :=
  ∫ y, v x y * row μ v y ∂μ

theorem projected_cont (hv : State μ v) : Continuous (projected μ v) :=
  integral_cont μ (f := fun x y => v x y * row μ v y)
    (hv.cont.mul ((row_cont hv).comp continuous_snd))

theorem projected_le (hv : State μ v) (x : X) : projected μ v x ≤ row μ v x := by
  have hs := integral_cs μ (section_cont hv x) (row_cont hv)
  rw [row_norm hv, mul_one, ← row_sq hv] at hs
  change (projected μ v x)^2 ≤ (row μ v x)^2 at hs
  have hm : 0 ≤ row μ v x := Real.sqrt_nonneg _
  nlinarith only [hs,hm]

end Slice
