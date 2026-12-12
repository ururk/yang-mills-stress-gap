import Mathlib

/-! Pasting independent copies of a finite product law. An injection into
the source coordinates ensures that each output uses fresh randomness. -/

noncomputable section
namespace Thermal
open MeasureTheory Set

abbrev Arrays (I U : Type) := (I → U) × (I → U) × (I → U) × (I → U)

def arraysLaw (I : Type) [Fintype I] {U : Type} [MeasurableSpace U] (ν : Measure U) :
    Measure (Arrays I U) :=
  let m := Measure.pi (fun _ : I => ν)
  m.prod (m.prod (m.prod m))

def get {I U : Type} (z : Arrays I U) (k : Fin 4) (i : I) : U :=
  ![z.1,z.2.1,z.2.2.1,z.2.2.2] k i

variable {I E X : Type} [Fintype I] [Fintype E] [MeasurableSpace X]

/-- Viewing the array of independent configurations as a single product. -/
theorem arrays_mp (I E : Type) [Fintype I] [Fintype E] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (z : Arrays I (E → X)) (j : Fin 4 × I × E) =>
      get z j.1 j.2.1 j.2.2) (arraysLaw I (Measure.pi fun _ : E => μ))
        (Measure.pi fun _ : Fin 4 × I × E => μ) := by
  let flat (z : Arrays I (E → X)) (j : Fin 4 × I × E) := get z j.1 j.2.1 j.2.2
  have hm : Measurable flat := by
    apply measurable_pi_iff.mpr
    rintro ⟨k,i,e⟩
    fin_cases k
    · exact (measurable_pi_apply e).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact (measurable_pi_apply e).comp ((measurable_pi_apply i).comp
        (measurable_fst.comp measurable_snd))
    · exact (measurable_pi_apply e).comp ((measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    · exact (measurable_pi_apply e).comp ((measurable_pi_apply i).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  let box (k : Fin 4) : Set (I → E → X) :=
    Set.pi univ fun i => Set.pi univ fun e => s (k,i,e)
  have he : flat ⁻¹' Set.pi univ s = box 0 ×ˢ box 1 ×ˢ box 2 ×ˢ box 3 := by
    ext z
    simp only [mem_preimage, Set.mem_univ_pi, Set.mem_prod, box]
    constructor
    · intro h
      exact ⟨fun i e => h (0,i,e), fun i e => h (1,i,e),
        fun i e => h (2,i,e), fun i e => h (3,i,e)⟩
    · rintro ⟨h₀,h₁,h₂,h₃⟩ ⟨k,i,e⟩
      fin_cases k
      · exact h₀ i e
      · exact h₁ i e
      · exact h₂ i e
      · exact h₃ i e
  rw [Measure.map_apply hm (MeasurableSet.pi countable_univ fun j _ => hs j), he]
  simp only [arraysLaw, Measure.prod_prod, box, Measure.pi_pi,
    Fintype.prod_prod_type, Fin.prod_univ_four, mul_assoc]

/-- Discarding unused coordinates preserves the product law. -/
theorem pick_mp (μ : Measure X) [IsProbabilityMeasure μ]
    (pick : E → I) (inj : Function.Injective pick) :
    MeasurePreserving (fun (z : I → X) e => z (pick e))
      (Measure.pi fun _ : I => μ) (Measure.pi fun _ : E => μ) := by
  have hm : Measurable (fun (z : I → X) e => z (pick e)) :=
    measurable_pi_iff.mpr fun e => measurable_pi_apply (pick e)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  let t := Function.extend pick s (fun _ => univ)
  have ht (e : E) : t (pick e) = s e := inj.extend_apply _ _ _
  have hout (i : I) (hi : i ∉ Set.range pick) : t i = univ :=
    Function.extend_apply' _ _ _ hi
  have he : (fun (z : I → X) e => z (pick e)) ⁻¹' Set.pi univ s = Set.pi univ t := by
    ext z
    simp only [mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i ∈ Set.range pick
      · obtain ⟨e,rfl⟩ := hi
        rw [ht]
        exact h e
      · rw [hout i hi]
        exact mem_univ _
    · intro h e
      rw [← ht e]
      exact h _
  rw [Measure.map_apply hm (MeasurableSet.pi countable_univ fun e _ => hs e), he, Measure.pi_pi]
  exact (Fintype.prod_of_injective pick inj (fun e => μ (s e)) (fun i => μ (t i))
    (fun i hi => by rw [hout i hi, measure_univ]) (fun e => by rw [ht])).symm

/-- Use one distinct source at each output edge and optionally change the
edge variable by a transformation preserving its one-site measure. -/
theorem paste_mp (μ : Measure X) [IsProbabilityMeasure μ]
    (pick : E → Fin 4 × I × E) (inj : Function.Injective pick) (f : E → X → X)
    (hf : ∀ e, MeasurePreserving (f e) μ μ) :
    MeasurePreserving (fun (z : Arrays I (E → X)) (e : E) =>
      f e (get z (pick e).1 (pick e).2.1 (pick e).2.2))
        (arraysLaw I (Measure.pi fun _ : E => μ)) (Measure.pi fun _ : E => μ) := by
  exact (measurePreserving_pi (fun _ : E => μ) (fun _ : E => μ) hf).comp
    ((pick_mp μ pick inj).comp (arrays_mp I E μ))

end Thermal
