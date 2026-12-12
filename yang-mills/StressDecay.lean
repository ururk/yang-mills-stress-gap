import Reflection

/-!
A summability estimate from the sign and monotonicity of physical two-point
values. No exponential bound enters this result.
-/
noncomputable section
namespace WilsonPair
open YangMills YangMills.Wilson
open Filter MeasureTheory

theorem telescope (A : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (j + 1 : ℝ) *
      ((A j - A (j+1)) - (A (j+1) - A (j+2)))) =
      A 0 - A n - n * (A n - A (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem weighted_bound (A : ℕ → ℝ) (ha : ∀ j, 0 ≤ A j)
    (hm : ∀ j, A (j+1) ≤ A j) (n : ℕ) :
    (∑ j ∈ Finset.range n, (j + 1 : ℝ) *
      ((A j - A (j+1)) - (A (j+1) - A (j+2)))) ≤ A 0 := by
  rw [telescope]
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hm n)))).trans
    (sub_le_self _ (ha n))

theorem triangular (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (j + 1 : ℝ)) = ((n:ℝ)+1)*(n+2)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {u : T.Tag}

/-- For j starting at zero the physical separation is j+1. -/
theorem polynomial (hs : Shape T u) (i : T.Character)
    (ha : ∀ j, 0 ≤ (sample T (some i) u j).re)
    (hm : ∀ j, (sample T (some i) u (j+1)).re ≤ (sample T (some i) u j).re) (n : ℕ) :
    (((n : ℝ) + 1) * (n + 2) / 2) * D T u i n ≤ (sample T (some i) u 0).re := by
  let A := fun j => (sample T (some i) u j).re
  have h : Antitone (D T u i) := antitone_nat_of_succ_le (hs.decreasing i)
  rw [← triangular, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (weighted_bound A ha hm (n+1))
  intro j hj
  exact mul_le_mul_of_nonneg_left (h (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (by positivity)

/-- A quantitative estimate on the ordered limit of the original Wilson measurements. -/
theorem averaged_polynomial (hr : T.Reconstructed) (hs : Shape T u)
    (ha : ∀ i j, 0 ≤ (sample T (some i) u j).re)
    (hm : ∀ i j, (sample T (some i) u (j+1)).re ≤ (sample T (some i) u j).re) (n : ℕ) :
    (((n : ℝ) + 1) * (n + 2) / 2) * (diff (sample T none u) n).re ≤
      (sample T none u 0).re := by
  let _ := hr.normalized
  have hi := (cont hr u 0).integrable_of_hasCompactSupport
    (μ := T.phaseMeasure) (HasCompactSupport.of_compactSpace _)
  have he : (∫ i, (sample T (some i) u 0).re ∂T.phaseMeasure) = (sample T none u 0).re := by
    refine (integral_re hi).trans ?_
    exact congrArg Complex.re (hr.mixture (fun _ : Fin 2 => u) _ (separated_pair 0))
  rw [← mixtureD hr, ← integral_const_mul, ← he]
  exact integral_mono
    (((contD hr u n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
    hi.re (fun i => polynomial hs i (ha i) (hm i) n)

end WilsonPair
