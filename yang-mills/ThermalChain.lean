import Mathlib

/-! Continuous kernels on compact state spaces. Replacing each state by a
measurable representative converging pointwise preserves every fixed cycle
integral in the limit. -/

noncomputable section
namespace Thermal
open MeasureTheory Filter TopologicalSpace
open scoped Topology

abbrev Kernel (X : Type) [TopologicalSpace X] := C(X × X, ℂ)

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def chain (μ : Measure X) (r : X → X) (K : Kernel X) (ls : List (Kernel X)) :
    X → X → ℂ :=
  List.rec (motive := fun _ : List (Kernel X) => Kernel X → X → X → ℂ)
    (fun M x y => M (r x, r y))
    (fun L _ tail M x y => ∫ z, M (r x, r z) * tail L z y ∂μ) ls K

@[simp] theorem chain_nil (μ : Measure X) (r : X → X) (K : Kernel X) (x y : X) :
    chain μ r K [] x y = K (r x, r y) := rfl

theorem chain_cons (μ : Measure X) (r : X → X) (K L : Kernel X)
    (ls : List (Kernel X)) (x y : X) :
    chain μ r K (L :: ls) x y = ∫ z, K (r x, r z) * chain μ r L ls z y ∂μ := rfl

def cycle (μ : Measure X) (r : X → X) (K : Kernel X) (ls : List (Kernel X)) : ℂ :=
  ∫ x, chain μ r K ls x x ∂μ

variable [CompactSpace X] [MetrizableSpace X] [BorelSpace X]

theorem chain_measurable (μ : Measure X) [SFinite μ] (r : X → X) (hr : Measurable r)
    (K : Kernel X) (ls : List (Kernel X)) :
    Measurable (fun p : X × X => chain μ r K ls p.1 p.2) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  induction ls generalizing K with
  | nil =>
    exact K.continuous.measurable.comp
      ((hr.comp measurable_fst).prodMk (hr.comp measurable_snd))
  | cons L ls ih =>
    have hm : Measurable (fun p : (X × X) × X =>
        K (r p.1.1, r p.2) * chain μ r L ls p.2 p.1.2) :=
      (K.continuous.measurable.comp
        ((hr.comp (measurable_fst.comp measurable_fst)).prodMk (hr.comp measurable_snd))).mul
        ((ih L).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact hm.stronglyMeasurable.integral_prod_right' (ν := μ) |>.measurable

omit [MetrizableSpace X] [BorelSpace X] in
theorem chain_bound (μ : Measure X) [IsProbabilityMeasure μ] (r : X → X)
    (K : Kernel X) (ls : List (Kernel X)) (x y : X) :
    ‖chain μ r K ls x y‖ ≤ ‖K‖ * (ls.map fun M => ‖M‖).prod := by
  induction ls generalizing K x with
  | nil => simpa using K.norm_coe_le_norm (r x, r y)
  | cons L ls ih =>
    rw [chain_cons, List.map_cons, List.prod_cons]
    refine (norm_integral_le_of_norm_le
      (integrable_const (μ := μ) (‖K‖ * (‖L‖ * (ls.map fun M => ‖M‖).prod))) ?_).trans_eq ?_
    · filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul (K.norm_coe_le_norm _) (ih L z) (norm_nonneg _) (norm_nonneg _)
    · simp

theorem chain_limit (μ : Measure X) [IsProbabilityMeasure μ] (r : ℕ → X → X)
    (hm : ∀ k, Measurable (r k)) (ht : ∀ x, Tendsto (fun k => r k x) atTop (𝓝 x))
    (K : Kernel X) (ls : List (Kernel X)) (x y : X) :
    Tendsto (fun k => chain μ (r k) K ls x y) atTop (𝓝 (chain μ id K ls x y)) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  induction ls generalizing K x with
  | nil => exact (K.continuous.tendsto (x, y)).comp ((ht x).prodMk_nhds (ht y))
  | cons L ls ih =>
    simp only [chain_cons, id_eq]
    apply tendsto_integral_of_dominated_convergence
      (fun _ : X => ‖K‖ * (‖L‖ * (ls.map fun M => ‖M‖).prod)) _ (integrable_const _) _
    · filter_upwards with z
      exact ((K.continuous.tendsto (x, z)).comp ((ht x).prodMk_nhds (ht z))).mul (ih L z)
    · intro k
      exact ((K.continuous.measurable.comp (measurable_const.prodMk (hm k))).mul
        ((chain_measurable μ (r k) (hm k) L ls).comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    · intro k
      filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul (K.norm_coe_le_norm _) (chain_bound μ _ L ls z y)
        (norm_nonneg _) (norm_nonneg _)

theorem cycle_limit (μ : Measure X) [IsProbabilityMeasure μ] (r : ℕ → X → X)
    (hm : ∀ k, Measurable (r k)) (ht : ∀ x, Tendsto (fun k => r k x) atTop (𝓝 x))
    (K : Kernel X) (ls : List (Kernel X)) :
    Tendsto (fun k => cycle μ (r k) K ls) atTop (𝓝 (cycle μ id K ls)) := by
  unfold cycle
  apply tendsto_integral_of_dominated_convergence
    (fun _ : X => ‖K‖ * (ls.map fun M => ‖M‖).prod)
    (fun k => ((chain_measurable μ (r k) (hm k) K ls).comp
      (measurable_id.prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const _) (fun k => ae_of_all _ fun x => chain_bound μ (r k) K ls x x)
  exact ae_of_all _ fun x => chain_limit μ r hm ht K ls x x

end Thermal
