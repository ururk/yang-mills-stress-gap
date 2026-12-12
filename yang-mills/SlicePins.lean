import SliceBase
import CutSwap

/-! Pinning coordinates on each side of the two-slice boundary. -/
noncomputable section
namespace Slice
open MeasureTheory WilsonCut
open scoped Classical

abbrev Pair (I X : Type) := (I → X) × (I → X)

abbrev law (I : Type) [Fintype I] {X : Type} [MeasurableSpace X] (μ : Measure X) :
    Measure (Pair I X) :=
  (Measure.pi (fun _ : I => μ)).prod (Measure.pi (fun _ : I => μ))

variable {I X : Type}

def mix (s t : Finset I) (z w : Pair I X) : Pair I X :=
  (splice (· ∈ s) w.1 z.1, splice (· ∈ t) w.2 z.2)

theorem mix_cont [TopologicalSpace X] (s t : Finset I) :
    Continuous (fun u : Pair I X × Pair I X => mix s t u.1 u.2) := by
  exact ((splice_continuous (· ∈ s)).comp
    ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))).prodMk
    ((splice_continuous (· ∈ t)).comp
      ((continuous_snd.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)))

variable [Fintype I] [MeasurableSpace X]

def pin (μ : Measure X) (p : Pair I X → ℝ) (s t : Finset I) (z : Pair I X) :=
  ∫ w, p (mix s t z w) ∂law I μ

private theorem columns {Y : Type} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (fun u : (Y × Y) × (Y × Y) => ((u.2.1,u.1.1), (u.2.2,u.1.2)))
      ((ν.prod ν).prod (ν.prod ν)) ((ν.prod ν).prod (ν.prod ν)) := by
  have hs : MeasurePreserving Prod.swap (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
  have hi := MeasurePreserving.id ν
  have ha := measurePreserving_prodAssoc ν ν ν
  have hb := measurePreserving_prodAssoc ν ν (ν.prod ν)
  have hc := ha.comp ((hs.prod hi).comp ha.symm)
  exact (hb.symm.comp ((hi.prod hc).comp hb)).comp Measure.measurePreserving_swap

theorem mix_mp (μ : Measure X) [IsProbabilityMeasure μ] (s t : Finset I) :
    MeasurePreserving (fun u : Pair I X × Pair I X => mix s t u.1 u.2)
      ((law I μ).prod (law I μ)) (law I μ) :=
  ((resample μ (· ∈ s)).prod (resample μ (· ∈ t))).comp
    (columns (Measure.pi fun _ : I => μ))

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {p : Pair I X → ℝ}

theorem pin_cont (hc : Continuous p) (s t : Finset I) : Continuous (pin μ p s t) := by
  have h := continuous_parametric_integral_of_continuous (μ := law I μ)
    (f := fun z w => p (mix s t z w)) (hc.comp (mix_cont s t)) isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

theorem pin_pos (hc : Continuous p) (hp : ∀ z, 0 < p z) (s t : Finset I) (z : Pair I X) :
    0 < pin μ p s t z := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hf : Continuous (fun w => p (mix s t z w)) :=
    hc.comp ((mix_cont s t).comp (continuous_const.prodMk continuous_id))
  rw [pin, integral_pos_iff_support_of_nonneg (fun _ => (hp _).le)
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp [Function.support, (hp _).ne']

theorem pin_integral (hc : Continuous p) (s t : Finset I) :
    (∫ z, pin μ p s t z ∂law I μ) = ∫ z, p z ∂law I μ := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let F (u : Pair I X × Pair I X) := p (mix s t u.1 u.2)
  have hf : Continuous F := hc.comp (mix_cont s t)
  have hm := mix_mp μ s t
  have h := integral_map (μ := (law I μ).prod (law I μ))
    hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at h
  have finite (ν : Measure (Pair I X)) [IsProbabilityMeasure ν] : SFinite ν := inferInstance
  have hsf := finite (law I μ)
  have hi : Integrable F ((law I μ).prod (law I μ)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (integral_prod F hi).symm.trans h.symm

omit [Fintype I] [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace.MetrizableSpace X] [BorelSpace X] in
theorem mix_mix [DecidableEq I] (s t a b : Finset I) (z w u : Pair I X) :
    mix s t (mix a b z w) u = mix (s ∩ a) (t ∩ b) z (mix s t w u) := by
  apply Prod.ext
  · funext i
    by_cases hs : i ∈ s <;> by_cases ha : i ∈ a <;> simp [mix, splice, hs, ha]
  · funext i
    by_cases ht : i ∈ t <;> by_cases hb : i ∈ b <;> simp [mix, splice, ht, hb]

theorem pin_pin [DecidableEq I] (hc : Continuous p) (s t a b : Finset I) :
    pin μ (pin μ p s t) a b = pin μ p (s ∩ a) (t ∩ b) := by
  funext z
  have hf : Continuous (fun w => p (mix (s ∩ a) (t ∩ b) z w)) :=
    hc.comp ((mix_cont _ _).comp (continuous_const.prodMk continuous_id))
  simpa only [pin, mix_mix] using pin_integral μ hf s t

end Slice
