import SlicePins
import SlicePressure
import SlicePhysical

/-! Recover the log density ratio by pinning the spatial coordinates.
Its physical mean is mutual information between opposite Wilson slices. -/
noncomputable section
namespace Slice
open MeasureTheory
open scoped WilsonCut

theorem terminal {I X : Type} [Fintype I] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {v : (I → X) → (I → X) → ℝ}
    (hv : State (Measure.pi (fun _ : I => μ)) v) (s : Finset I)
    (hloc : ∀ x x' y y', (∀ e ∈ s, x e = x' e) → (∀ e ∈ s, y e = y' e) →
      v x y = v x' y') (z : Pair I X) :
    Real.log (pin μ (joint v) s s z) - Real.log (pin μ (joint v) s ∅ z) -
    Real.log (pin μ (joint v) ∅ s z) + Real.log (pin μ (joint v) ∅ ∅ z) =
    contrast (Measure.pi (fun _ : I => μ)) v z := by
  let ν := Measure.pi (fun _ : I => μ)
  have hss (w : Pair I X) : joint v (mix s s z w) = joint v z := by
    exact congrArg (· ^ 2) (hloc _ _ _ _ (by intros e he; simp [mix, WilsonCut.splice, he])
      (by intros e he; simp [mix, WilsonCut.splice, he]))
  have hs0 (w : Pair I X) : joint v (mix s ∅ z w) = (v z.1 w.2)^2 := by
    exact congrArg (· ^ 2) (hloc _ _ _ _ (by intros e he; simp [mix, WilsonCut.splice, he])
      (by intros e _; simp [mix, WilsonCut.splice]))
  have h0s (w : Pair I X) : joint v (mix ∅ s z w) = (v z.2 w.1)^2 := by
    rw [hv.symm z.2 w.1]
    exact congrArg (· ^ 2) (hloc _ _ _ _ (by intros e _; simp [mix, WilsonCut.splice])
      (by intros e he; simp [mix, WilsonCut.splice, he]))
  have h00 (w : Pair I X) : mix ∅ ∅ z w = w := by
    ext <;> simp [mix, WilsonCut.splice]
  have hx : pin μ (joint v) s ∅ z = (row ν v z.1)^2 := by
    rw [row_sq hv]
    simpa [pin, hs0] using integral_fun_snd (μ:=ν) (ν:=ν) (fun y => (v z.1 y)^2)
  have hy : pin μ (joint v) ∅ s z = (row ν v z.2)^2 := by
    rw [row_sq hv]
    simpa [pin, h0s] using integral_fun_fst (μ:=ν) (ν:=ν) (fun x => (v z.2 x)^2)
  have hz : pin μ (joint v) ∅ ∅ z = 1 := by
    simp only [pin, h00]
    exact joint_norm hv
  have hp : pin μ (joint v) s s z = joint v z := by simp [pin, hss]
  rw [hx, hy, hz, hp, Real.log_one, add_zero]
  rfl

variable {g : YangMills.GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
  (β : ℝ) (h : ℕ+) (i : Fin 4)

theorem row_local : On h (row (prior μ h i) (amplitude μ β h i)) := by
  intro x x' hx
  have he (y : Rect.Configuration g (shape h i)) :
      amplitude μ β h i x y = amplitude μ β h i x' y :=
    wave_local μ β h hx (fun _ _ => rfl)
  simp only [row, he]

theorem info_physical [μ.IsHaarMeasure] :
    information μ β h i =
    (∫ U, Real.exp (-β * Rect.wilsonEnergy U) *
      contrast (prior μ h i) (amplitude μ β h i)
        (Rect.view h.val (1 : Fin 2) U, Rect.view h.val (0 : Fin 2) U)
        ∂(prior μ h i)) / Rect.normalizer μ (shape h i) β := by
  have hv := state μ β h i
  have hc := contrast_cont hv
  unfold information info
  refine (integral_prod (μ:=prior μ h i) (ν:=prior μ h i) _
    (compact_int ((joint_cont hv).mul hc))).trans ?_
  refine physical_joint μ β h (shape_time h i)
    (A := fun x y => contrast (prior μ h i) (amplitude μ β h i) (x,y)) hc ?_
  intro x x' y y' hx hy
  have he : amplitude μ β h i x y = amplitude μ β h i x' y' := wave_local μ β h hx hy
  simp only [contrast, joint, he, row_local μ β h i x x' hx, row_local μ β h i y y' hy]

end Slice
