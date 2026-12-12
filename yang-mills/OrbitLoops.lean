import OrbitFold
import OrbitPins
import OrbitTree

/-! Gauge fixing removes every tree link from both observation lists
without changing affinity or mutual information. -/
noncomputable section
namespace Orbit
open MeasureTheory Slice Finset
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) (h : ℕ+) (i : Fin 4)

theorem coordinates :
    ∃ T ⊆ boundary h i, Fixable T ∧
      (boundary h i \ T).card = 128 * 2^i.val * h.val^3 + 1 := by
  obtain ⟨T,he,hf,hc⟩ := tree h i
  refine ⟨T,he,hf,?_⟩
  rw [card_sdiff_of_subset he,boundary_card_eq]
  rw [boundary_card_eq] at hc
  simp only [mul_assoc] at hc ⊢
  omega

theorem trim_local {T : Finset (Edges h i)} {x x' y y' : Rect.Configuration g (shape h i)}
    (hx : ∀ e ∈ boundary h i \ T, x e = x' e)
    (hy : ∀ e ∈ boundary h i \ T, y e = y' e) :
    trim T (amplitude μ β h i) x y = trim T (amplitude μ β h i) x' y' := by
  have he {u v : Rect.Configuration g (shape h i)} (hu : ∀ e ∈ boundary h i \ T, u e = v e)
      (e : Edges h i) (hg : Rect.atSlice h.val e) : clip T u e = clip T v e := by
    by_cases ht : e ∈ T
    · simp [clip,WilsonCut.splice,ht]
    · simp [clip,WilsonCut.splice,ht,hu e (mem_sdiff.mpr ⟨(mem_boundary h i e).mpr hg,ht⟩)]
  exact wave_local μ β h (he hx) (he hy)

variable [μ.IsHaarMeasure]

theorem gauge : Invariant (amplitude μ β h i) := amplitude_act μ β h i

theorem trim_score {T : Finset (Edges h i)} (ht : Fixable T) :
    affinity (prior μ h i) (trim T (amplitude μ β h i)) = score μ β h i :=
  trim_affinity (state μ β h i) (gauge μ β h i) ht

theorem trim_information {T : Finset (Edges h i)} (ht : Fixable T) :
    info (prior μ h i) (trim T (amplitude μ β h i)) = information μ β h i :=
  trim_info (state μ β h i) (gauge μ β h i) ht

theorem trim_bound {T : Finset (Edges h i)} (ht : Fixable T)
    (A B : Reveal (boundary h i \ T)) :
    information μ β h i ≤ total μ (joint (trim T (amplitude μ β h i))) A B := by
  rw [← trim_information μ β h i ht]
  exact mean_bound μ (trim_state (state μ β h i) (gauge μ β h i) ht) A B
    (fun _ _ _ _ => trim_local μ β h i)

omit [μ.IsHaarMeasure] in
theorem trim_pins (T s t : Finset (Edges h i)) (z : Values g h i) :
    pin μ (joint (trim T (amplitude μ β h i))) s t z =
      pin μ (joint (amplitude μ β h i)) (T ∪ s) (T ∪ t) (mix T T (1,1) z) :=
  pin_union μ (joint (amplitude μ β h i)) T s t (1,1) z

end Orbit
