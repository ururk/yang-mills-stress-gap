import ThermalProduct
import ThermalWords

/-! Changing the auxiliary probability space of a strip does not change
its cyclic integrals when the half-strip weights factor through the map. -/
noncomputable section
namespace Thermal
open MeasureTheory

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  [TopologicalSpace.MetrizableSpace Y] [CompactSpace Y] [BorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]

theorem partition_map {f : X → Y} (hf : MeasurePreserving f μ ν)
    (u : Triple X) (v : Triple Y) (he : ∀ t x a, u (t,x,a) = v (f t,f x,f a))
    (H : ℕ) (hH : 0 < H) :
    partition μ (strip μ u 1) H = partition ν (strip ν v 1) H := by
  let _ : NeZero H := ⟨hH.ne'⟩
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let I := Fin H
  let m := Measure.pi (fun _ : I => μ)
  let n := Measure.pi (fun _ : I => ν)
  have ht : MeasurePreserving (fun (z : I → X) i => f (z i)) m n :=
    measurePreserving_pi _ _ (fun _ => hf)
  have : IsProbabilityMeasure m := by unfold m; infer_instance
  have : IsProbabilityMeasure n := by unfold n; infer_instance
  have hp := ht.prod (ht.prod (ht.prod ht))
  let J := fun z : Arrays (Fin H) Y => ∏ i : Fin H,
    localFactor v 1 (z.1 i) (z.1 (i+1)) (z.2.1 i) (z.2.2.1 i) (z.2.2.2 i)
  have hc : Continuous J := by unfold J localFactor; fun_prop
  have hi := integral_map (μ := m.prod (m.prod (m.prod m))) hp.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hp.map_eq] at hi
  rw [partition,partition,empty_list,empty_list,
    loop_integral μ u _ (by simp) (fun _ : Fin H => 1) (by intro i; simp),
    loop_integral ν v _ (by simp) (fun _ : Fin H => 1) (by intro i; simp)]
  simp only [localFactor, he, ContinuousMap.one_apply, mul_one]
  simp only [J,localFactor, ContinuousMap.one_apply,mul_one] at hi
  exact congrArg Complex.re hi.symm

end Thermal
