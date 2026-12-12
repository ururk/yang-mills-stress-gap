import BondDensity
import SliceRows

/-! Each nonnegative component can have its own bounded witness of zero
mean. A common lower envelope of the witnesses bounds the total error. -/
noncomputable section
namespace Bond
open MeasureTheory Slice

private theorem lower_envelope {I : Type} [Fintype I] {d : ℝ} (hd : 0 ≤ d)
    (u f : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hf : ∀ i, |f i| ≤ 1) :
    d - (∑ i, d * (1 - f i)) ≤ |d - ∑ i, u i| + ∑ i, u i * f i := by
  let s := ∑ i, (1 - f i)
  let t := max (-1) (1 - s)
  have hn (i : I) : 0 ≤ 1 - f i := sub_nonneg.mpr (abs_le.mp (hf i)).2
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => hn i
  have ht : |t| ≤ 1 := abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (by linarith only [hs])⟩
  have htf (i : I) : t ≤ f i := by
    have hh : 1 - f i ≤ s :=
      Finset.single_le_sum (f := fun j => 1 - f j) (fun j _ => hn j) (Finset.mem_univ i)
    exact max_le (abs_le.mp (hf i)).1 (by linarith only [hh])
  have herr : (d - ∑ i, u i) * t ≤ |d - ∑ i, u i| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  calc
    _ = d * (1 - s) := by rw [← Finset.mul_sum,mul_sub,mul_one]
    _ ≤ d * t := mul_le_mul_of_nonneg_left (le_max_right _ _) hd
    _ = (d - ∑ i, u i) * t + (∑ i, u i) * t := by ring
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact add_le_add herr (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htf i) (hu i))

theorem mixture {X I : Type} [Fintype I] [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {D : X → ℝ} (hd : Continuous D) (hd0 : ∀ x, 0 ≤ D x)
    (u f : I → X → ℝ) (hu : ∀ i, Continuous (u i)) (hu0 : ∀ i x, 0 ≤ u i x)
    (hf : ∀ i, Continuous (f i)) (hf1 : ∀ i x, |f i x| ≤ 1)
    (hc : ∀ i, (∫ x, u i x * f i x ∂ν) = 0) :
    (∫ x, D x ∂ν) - (∑ i, ∫ x, D x * (1 - f i x) ∂ν) ≤
      ∫ x, |D x - ∑ i, u i x| ∂ν := by
  have ha (i : I) : Integrable (fun x => D x * (1 - f i x)) ν :=
    compact_int (hd.mul (continuous_const.sub (hf i)))
  have hb (i : I) : Integrable (fun x => u i x * f i x) ν :=
    compact_int ((hu i).mul (hf i))
  have he : Integrable (fun x => |D x - ∑ i, u i x|) ν :=
    compact_int (hd.sub (continuous_finsetSum _ (fun i _ => hu i))).abs
  have hA := integrable_finsetSum Finset.univ (fun i _ => ha i)
  have hB := integrable_finsetSum Finset.univ (fun i _ => hb i)
  have ht : (∫ x, D x - (∑ i, D x * (1 - f i x)) ∂ν) ≤
      ∫ x, |D x - ∑ i, u i x| + (∑ i, u i x * f i x) ∂ν :=
    integral_mono ((compact_int hd).sub hA) (he.add hB)
      fun x => lower_envelope (hd0 x) (fun i => u i x) (fun i => f i x)
        (fun i => hu0 i x) (fun i => hf1 i x)
  rw [integral_sub (compact_int hd) hA, integral_add he hB,
    integral_finsetSum _ (fun i _ => ha i), integral_finsetSum _ (fun i _ => hb i)] at ht
  simpa only [hc, Finset.sum_const_zero, add_zero] using ht

end Bond
