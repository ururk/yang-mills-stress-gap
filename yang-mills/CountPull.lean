import ThermalKernel

/-! A common measure-preserving change of variables on the boundary
states preserves every transfer cycle. -/
noncomputable section
namespace Count
open Thermal MeasureTheory

variable {X : Type} [TopologicalSpace X]

def pull (R : X → X) (hR : Continuous R) (M : Kernel X) : Kernel X :=
  ⟨fun p => M (R p.1, R p.2), M.continuous.comp
    ((hR.comp continuous_fst).prodMk (hR.comp continuous_snd))⟩

@[simp] theorem pull_apply (R : X → X) (hR : Continuous R) (M : Kernel X) (x y : X) :
    pull R hR M (x,y) = M (R x,R y) := rfl

variable [MeasurableSpace X] [TopologicalSpace.MetrizableSpace X]
    [CompactSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (R : X → X) (hR : Continuous R) (hp : MeasurePreserving R μ μ)

include hp in
theorem chain_pull (K : Kernel X) (ls : List (Kernel X)) (x y : X) :
    chain μ id (pull R hR K) (ls.map (pull R hR)) x y =
      chain μ id K ls (R x) (R y) := by
  induction ls generalizing K x with
  | nil => rfl
  | cons L ls ih =>
    rw [List.map_cons, chain_cons, chain_cons]
    simp only [id_eq, pull_apply, ih]
    have hm : Measurable (fun z => K (R x,z) * chain μ id L ls z (R y)) :=
      (K.continuous.measurable.comp (measurable_const.prodMk measurable_id)).mul
        ((chain_measurable μ id measurable_id L ls).comp (measurable_id.prodMk measurable_const))
    have he := integral_map (μ := μ) hp.measurable.aemeasurable hm.aestronglyMeasurable
    rw [hp.map_eq] at he
    exact he.symm

include hp in
theorem loop_pull (ls : List (Kernel X)) :
    loop μ id (ls.map (pull R hR)) = loop μ id ls := by
  cases ls with
  | nil => rfl
  | cons K ls =>
    simp only [List.map_cons, loop, cycle, chain_pull μ R hR hp]
    have hm : Measurable (fun z => chain μ id K ls z z) :=
      (chain_measurable μ id measurable_id K ls).comp (measurable_id.prodMk measurable_id)
    have he := integral_map (μ := μ) hp.measurable.aemeasurable hm.aestronglyMeasurable
    rw [hp.map_eq] at he
    exact congrArg Complex.re he.symm

include hp in
theorem represent_pull {K M : Kernel X} {A : ℕ → ℝ} {B : ℝ} {H : ℕ}
    (he : ∀ x y, K (R x,R y) = K (x,y))
    (hr : Represents μ K M H A B) :
    Represents μ K (pull R hR M) H A B := by
  have hK : pull R hR K = K := by
    ext ⟨x,y⟩ : 1
    exact he x y
  refine ⟨hr.positive, fun x y => hr.symmetric (R x) (R y), ?_, ?_⟩
  · intro j hj hjH
    refine Eq.trans ?_ (hr.pair j hj hjH)
    simpa only [pairWord, List.map_append, List.map_replicate, List.map_cons,
      List.map_nil, hK] using loop_pull μ R hR hp (pairWord K M H j)
  · refine Eq.trans ?_ hr.fourth
    simpa only [fourWord, List.map_append, List.map_replicate, hK]
      using loop_pull μ R hR hp (fourWord K M H)

end Count
