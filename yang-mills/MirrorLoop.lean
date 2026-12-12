import SeamFaces
import MirrorTrace

/-! A trace estimate for two opposite insertions passes first to continuous
positive kernels and then to a pair of equally weakened Wilson strips. -/
noncomputable section
namespace Mirror
open YangMills (GaugeGroup timeAxis)
open Thermal MeasureTheory Filter Seam
open scoped WilsonCut ComplexOrder

variable {X : Type} [TopologicalSpace X]

private theorem cut_word (f : ℝ → Kernel X) (β s : ℝ) (h : ℕ) [NeZero h] :
    (List.ofFn fun i => f (weaken β (firstCut h) (secondCut h) s s i)) =
      pairWord (f β) (f (β - s*β)) (2*h) h := by
  have hh := NeZero.ne h
  unfold pairWord
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_replicate,
      List.length_singleton]
    omega
  intro i hi hi'
  simp only [List.length_ofFn] at hi
  simp only [List.getElem_ofFn, weaken, firstCut, secondCut, Fin.ext_iff,
    List.getElem_append, List.getElem_replicate, List.getElem_singleton,
    List.length_append, List.length_replicate, List.length_singleton]
  split_ifs <;> first | rfl | omega | simp only [sub_zero]

theorem loop_bound [MeasurableSpace X] [TopologicalSpace.MetrizableSpace X]
    [CompactSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K J : Kernel X} (hk : Positive K) (hj : Positive J) {h : ℕ} (hh : 2 ≤ h) (r : ℝ) :
    (h:ℝ)*r^2 * loop μ id (pairWord K J (2*h) h) ≤
      r^(2*h) * partition μ J (2*h) + ((h:ℝ)-1) * partition μ K (2*h) := by
  obtain ⟨G,hG⟩ := grids X
  have hl := loop_limit μ (fun k => (G k).approx) (fun k => (G k).approx_measurable) hG
  apply le_of_tendsto_of_tendsto
    ((hl (pairWord K J (2*h) h)).const_mul ((h:ℝ)*r^2))
    (((hl (emptyWord J (2*h))).const_mul (r^(2*h))).add
      ((hl (emptyWord K (2*h))).const_mul ((h:ℝ)-1)))
  refine Eventually.of_forall fun k => ?_
  simp only [(G k).pair_eq μ, (G k).empty_eq μ K (2*h) (by omega),
    (G k).empty_eq μ J (2*h) (by omega), show 2*h-1-h = h-1 by omega,
    Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using trace_bound ((G k).pos μ hk) ((G k).pos μ hj) hh r

theorem tilt_bound {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] (β : ℝ) {l : Rect.Size} {h : ℕ} [NeZero h] (hh : 2 ≤ h)
    (hl : (l timeAxis).val = 2*(2*h)*1) (s r : ℝ) :
    (h:ℝ)*r^2 * tilt (Rect.prior g l μ) (base β) (bill β (firstCut h))
        (bill β (secondCut h)) s s ≤
      r^(2*h) * Rect.normalizer μ l (β-s*β) + ((h:ℝ)-1) * Rect.normalizer μ l β := by
  have hH : 2 ≤ 2*h := by omega
  rw [partial_coupling μ β hl hH, cut_word (fun b => Rect.axisKernel μ b 1 l) β s h,
    ← Rect.partition_eq μ 1 (by decide) hl hH (β-s*β),
    ← Rect.partition_eq μ 1 (by decide) hl hH β]
  exact loop_bound _ (Rect.axis_pos μ β 1 l) (Rect.axis_pos μ (β-s*β) 1 l) hh r

end Mirror
