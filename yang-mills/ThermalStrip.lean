import ThermalKernel

/-! Reflect two halves of a transfer strip across a common middle state.
The unmarked strip is positive and a reflection-compatible mark gives a
Hermitian kernel. -/

noncomputable section
namespace Thermal
open MeasureTheory TopologicalSpace

abbrev Triple (X : Type) [TopologicalSpace X] := C(X × X × X, ℂ)

variable {X : Type} [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

omit [MetrizableSpace X] in
private lemma cont_average {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    [CompactSpace Y] {f : Y → X → ℂ} (hf : Continuous (fun p : Y × X => f p.1 p.2)) :
    Continuous (fun y => ∫ z, f y z ∂μ) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  apply continuous_of_dominated (F := f) (bound := fun _ => B)
  · intro y
    exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact fun y => ae_of_all μ fun z => hB (y,z) (Set.mem_univ _)
  · exact integrable_const _
  · exact ae_of_all μ fun z => hf.comp (continuous_id.prodMk continuous_const)

/-- The two outer states are x and y, the common middle state is t, and
a and b range independently over the interiors of the reflected halves. -/
def strip (w F : Triple X) : Kernel X where
  toFun p := ∫ t, ∫ a, ∫ b, star (w (t,p.1,a)) * w (t,p.2,b) * F (t,a,b) ∂μ ∂μ ∂μ
  continuous_toFun := by
    apply cont_average μ
    apply cont_average μ
    apply cont_average μ
    fun_prop

theorem strip_apply (w F : Triple X) (x y : X) :
    strip μ w F (x,y) =
      ∫ t, ∫ a, ∫ b, star (w (t,x,a)) * w (t,y,b) * F (t,a,b) ∂μ ∂μ ∂μ := rfl

theorem strip_pos (w : Triple X) : Positive (strip μ w 1) := by
  refine of_gram _ μ (fun x t => ∫ a, w (t,x,a) ∂μ) ?_ ?_
  · intro x
    apply cont_average μ
    fun_prop
  · intro x y
    rw [strip_apply]
    apply integral_congr_ae
    filter_upwards with t
    simp only [ContinuousMap.one_apply, mul_one, integral_const_mul,
      integral_mul_const, Complex.star_def, integral_conj]

theorem strip_symm (w F : Triple X) (h : ∀ t a b, star (F (t,b,a)) = F (t,a,b)) :
    Symmetric (strip μ w F) := by
  let : MetricSpace X := metrizableSpaceMetric X
  intro x y
  rw [Complex.star_def, strip_apply, strip_apply, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  have hc : Continuous (fun p : X × X => star (w (t,y,p.1)) * w (t,x,p.2) * F (t,p.1,p.2)) :=
    by fun_prop
  rw [integral_integral_swap (μ := μ) (ν := μ) (f := fun a b =>
    star (w (t,y,a)) * w (t,x,b) * F (t,a,b))
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards with a
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with b
  rw [← Complex.star_def, star_mul, star_mul, star_star, h]
  ring

end Thermal
