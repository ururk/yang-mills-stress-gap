import ThermalCycle
import ThermalStrip
import ThermalPaste

/-! Expand each strip into three independent integrations. The outer states
are shared between neighboring strips and are integrated only once. -/

noncomputable section
namespace Thermal
open MeasureTheory

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def localFactor (w F : Triple X) (x y t a b : X) : ℂ :=
  star (w (t,x,a)) * w (t,y,b) * F (t,a,b)

variable [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

private theorem arrays_integral {I : Type} [Fintype I]
    (f : Arrays I X → ℂ) (hf : Continuous f) :
    (∫ z, f z ∂arraysLaw I μ) =
      ∫ x, ∫ t, ∫ a, ∫ b, f (x,t,a,b) ∂Measure.pi (fun _ => μ)
        ∂Measure.pi (fun _ => μ) ∂Measure.pi (fun _ => μ) ∂Measure.pi (fun _ => μ) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let m := Measure.pi (fun _ : I => μ)
  have sm : SFinite m := by unfold m; infer_instance
  have smm : SFinite (m.prod m) := Measure.prod.instSFinite
  unfold arraysLaw
  dsimp only
  rw [integral_prod f (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_prod (μ := m) (ν := m.prod m)]
  · apply integral_congr_ae
    filter_upwards with t
    exact integral_prod (μ := m) (ν := m) (fun p => f (x,t,p))
      ((hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  · exact (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

omit [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X] in
private theorem independent {I : Type} [Fintype I] (g : I → X → X → X → ℂ) :
    (∏ i, ∫ t, ∫ a, ∫ b, g i t a b ∂μ ∂μ ∂μ) =
      ∫ t : I → X, ∫ a : I → X, ∫ b : I → X, ∏ i, g i (t i) (a i) (b i)
        ∂Measure.pi (fun _ => μ) ∂Measure.pi (fun _ => μ) ∂Measure.pi (fun _ => μ) := by
  rw [← integral_fintype_prod_eq_prod (E := fun _ : I => X) (μ := fun _ => μ)
    (fun i t => ∫ a, ∫ b, g i t a b ∂μ ∂μ)]
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_fintype_prod_eq_prod (E := fun _ : I => X) (μ := fun _ => μ)
    (fun i a => ∫ b, g i (t i) a b ∂μ)]
  apply integral_congr_ae
  filter_upwards with a
  exact (integral_fintype_prod_eq_prod (E := fun _ : I => X) (μ := fun _ => μ)
    (fun i b => g i (t i) (a i) b)).symm

theorem loop_integral (w : Triple X) {H : ℕ} [NeZero H]
    (ls : List (Kernel X)) (hlen : ls.length = H) (F : Fin H → Triple X)
    (he : ∀ i : Fin H, (ls[i.val]'(by omega)) = strip μ w (F i)) :
    loop μ id ls =
      (∫ z : Arrays (Fin H) X, ∏ i : Fin H, localFactor w (F i) (z.1 i) (z.1 (i+1))
        (z.2.1 i) (z.2.2.1 i) (z.2.2.2 i) ∂arraysLaw (Fin H) μ).re := by
  rw [cycle_integral μ ls hlen, arrays_integral μ]
  · apply congrArg Complex.re
    apply integral_congr_ae
    filter_upwards with x
    simp only [he, strip_apply]
    exact independent μ (fun i => localFactor w (F i) (x i) (x (i+1)))
  · unfold localFactor
    fun_prop

/-- The half-strip weights may vary separately on each strip. -/
theorem varying {H : ℕ} [NeZero H] (w : Fin H → Triple X)
    (ls : List (Kernel X)) (hlen : ls.length = H) (F : Fin H → Triple X)
    (he : ∀ i : Fin H, (ls[i.val]'(by omega)) = strip μ (w i) (F i)) :
    loop μ id ls =
      (∫ z : Arrays (Fin H) X, ∏ i : Fin H, localFactor (w i) (F i) (z.1 i) (z.1 (i+1))
        (z.2.1 i) (z.2.2.1 i) (z.2.2.2 i) ∂arraysLaw (Fin H) μ).re := by
  rw [cycle_integral μ ls hlen, arrays_integral μ]
  · apply congrArg Complex.re
    apply integral_congr_ae
    filter_upwards with x
    simp only [he, strip_apply]
    exact independent μ (fun i => localFactor (w i) (F i) (x i) (x (i+1)))
  · unfold localFactor
    fun_prop

end Thermal
