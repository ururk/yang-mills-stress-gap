import SeamCovariance
import RectBridge
import SeamPositive

/-! Deleting every plaquette coupling in a strip replaces its transfer
kernel by one. The four deletion choices give the same corner integrals
as the reciprocal-kernel insertions. -/

noncomputable section
namespace Seam
open Thermal MeasureTheory
open scoped WilsonCut

def off {H : ℕ} (β : ℝ) (s : Finset (Fin H)) (i : Fin H) : ℝ :=
  if i ∈ s then 0 else β

variable {g : YangMills.GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
  (β : ℝ) (d : ℕ+) (l : Rect.Size)

theorem axis_zero : Rect.axisKernel μ 0 d l = 1 := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  rw [Rect.axisKernel, strip_apply]
  simp [Rect.boltz]

theorem off_loop {H : ℕ} [NeZero H] (s : Finset (Fin H)) :
    loop (Rect.prior g l μ) id (List.ofFn (fun i => Rect.axisKernel μ (off β s i) d l)) =
      num (Rect.prior g l μ) (Rect.axisKernel μ β d l) H
        (∏ i ∈ s, mark (Rect.axisKernel μ β d l) i) := by
  have hn : ∀ z, Rect.axisKernel μ β d l z ≠ 0 :=
    fun z => axis_nonzero μ β d l z.1 z.2
  rw [num_cuts _ hn]
  refine congrArg (loop _ id) (congrArg List.ofFn (funext fun i => ?_))
  by_cases hi : i ∈ s <;> simp [off, hi, axis_zero]

theorem four_values (h : ℕ) [NeZero h] :
    let Z := fun s : Finset (Fin (2*h)) =>
      num (Rect.prior g l μ) (Rect.axisKernel μ β d l) (2*h)
        (∏ i ∈ s, mark (Rect.axisKernel μ β d l) i)
    Z ∅ = partition (Rect.prior g l μ) (Rect.axisKernel μ β d l) (2*h) ∧
    Z {firstCut h} = opened (Rect.prior g l μ) (Rect.axisKernel μ β d l) (2*h) ∧
    Z {secondCut h} = opened (Rect.prior g l μ) (Rect.axisKernel μ β d l) (2*h) ∧
    Z {firstCut h,secondCut h} = twice (Rect.prior g l μ) (Rect.axisKernel μ β d l) h := by
  have hn : ∀ z, Rect.axisKernel μ β d l z ≠ 0 :=
    fun z => axis_nonzero μ β d l z.1 z.2
  have hd : firstCut h ≠ secondCut h := by
    have hh := NeZero.ne h
    simp only [firstCut, secondCut, ne_eq, Fin.ext_iff]
    omega
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [num_cuts _ hn]
    simp [partition, emptyWord, List.ofFn_const]
  · rw [Finset.prod_singleton, num_mark _ hn]
  · rw [Finset.prod_singleton, num_mark _ hn]
  · rw [Finset.prod_pair hd, num_pair _ hn]

end Seam
