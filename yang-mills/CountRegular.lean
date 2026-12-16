import StressGap

/-! Shape of the second difference for an arbitrary family of Laplace
limits. This uses the same compact moment proof as Moments.lean. -/
noncomputable section
namespace Count
open YangMills MeasureTheory WilsonPair Filter

private lemma moment_int (μ : Measure Interval) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun x : Interval => (x : ℝ)^n) μ :=
  (continuous_subtype_val.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)



private lemma wt_int (μ : Measure Interval) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (wt n) μ :=
  (show Continuous (wt n) by unfold wt; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma wt_pos (n : ℕ) (x : Interval) : 0 ≤ wt n x :=
  mul_nonneg (pow_nonneg x.property.1 n) (sq_nonneg _)

private lemma wt_step (n : ℕ) (x : Interval) : wt (n+1) x = wt n x * (x : ℝ) := by
  unfold wt
  rw [pow_succ, mul_right_comm]

private lemma convex (μ : Measure Interval) [IsFiniteMeasure μ] (n : ℕ) :
    (∫ x, wt (n+1) x ∂μ)^2 ≤ (∫ x, wt n x ∂μ) * (∫ x, wt (n+2) x ∂μ) := by
  let b := ∫ x, wt (n+1) x ∂μ
  let a := ∫ x, wt n x ∂μ
  have ha : 0 ≤ a := integral_nonneg (wt_pos _)
  rcases ha.eq_or_lt with hz | hp
  · have hb : b ≤ a := by
      apply integral_mono (wt_int μ _) (wt_int μ _)
      intro x
      rw [wt_step]
      exact mul_le_of_le_one_right (wt_pos _ _) x.property.2
    have hb0 : b = 0 := le_antisymm (hb.trans hz.ge) (integral_nonneg (wt_pos _))
    change b ^ 2 ≤ a * _
    rw [hb0, ← hz, zero_mul, zero_pow (by decide : 2 ≠ 0)]
  have h := integral_mono (μ := μ) ((wt_int μ (n+1)).const_mul (2*a*b))
    (((wt_int μ (n+2)).const_mul (a^2)).add ((wt_int μ n).const_mul (b^2)))
    (show (fun x => 2*a*b * wt (n+1) x) ≤
        (fun x => a^2 * wt (n+2) x) + (fun x => b^2 * wt n x) from by
      intro x
      simp only [Pi.add_apply, wt_step]
      nlinarith [mul_nonneg (wt_pos n x) (sq_nonneg (a * (x:ℝ) - b))])
  rw [integral_add' ((wt_int μ (n+2)).const_mul (a^2)) ((wt_int μ n).const_mul (b^2)),
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  change 2*a*b*b ≤ a^2 * _ + b^2*a at h
  change b^2 ≤ a * _
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem regular {X : Type} (a : X → ℕ → ℂ)
    (h : ∀ i, ∃ μ, LaplaceLimit μ (a i)) :
    let d := fun i j => (diff (a i) j).re
    (∀ i j, 0 ≤ d i j) ∧ (∀ i j, d i (j+1) ≤ d i j) ∧
      (∀ i j, d i (j+1) ^ 2 ≤ d i j * d i (j+2)) := by
  have step (i : X) : ∃ μ : Measure Interval, IsFiniteMeasure μ ∧
      ∀ n : ℕ, (diff (a i) n).re = ∫ x, wt n x ∂μ := by
    obtain ⟨_,hl⟩ := h i
    obtain ⟨μ, hf, he⟩ := hl.represent
    refine ⟨μ, hf, fun n => ?_⟩
    unfold diff
    simp only [Complex.sub_re, he]
    have hi := moment_int μ
    rw [← integral_sub (hi n) (hi (n+1)), ← integral_sub (hi (n+1)) (hi (n+2))]
    refine (integral_sub ((hi n).sub (hi (n+1))) ((hi (n+1)).sub (hi (n+2)))).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.sub_apply, wt, pow_succ]
    ring
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i j
    obtain ⟨μ, _, hμ⟩ := step i
    rw [hμ]
    exact integral_nonneg (wt_pos _)
  · intro i j
    obtain ⟨μ, hf, hμ⟩ := step i
    rw [hμ, hμ]
    apply integral_mono (wt_int μ _) (wt_int μ _)
    intro x
    rw [wt_step]
    exact mul_le_of_le_one_right (wt_pos _ _) x.property.2
  · intro i j
    obtain ⟨μ, hf, hμ⟩ := step i
    rw [hμ, hμ, hμ]
    exact convex μ j

theorem no_band {m : ℝ} (d : ℕ → ℝ)
    (hr : ∀ j, d (j+1) ≤ Real.exp (-m) * d j)
    (μ : Measure Spacetime) [IsFiniteMeasure μ] (hd : Dominated μ d) :
    μ (Spectral.band m) = 0 := by
  have ub (j : ℕ) : d j ≤ d 0 * Real.exp (-m * (j : ℝ)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine (hr j).trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans ?_)
      rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add]
      exact le_of_eq (by ring)
  apply PhaseDecay.band_null_of_frequent_second_diff μ (C := d 0 * Real.exp m)
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine (hd j).trans ((ub j).trans ?_)
  rw [mul_assoc, ← Real.exp_add, Nat.cast_succ, show m + -m * ((j : ℝ) + 1) = -m * j by ring]

end Count
