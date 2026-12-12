import StressDecay

/-!
The phase input can be stated as a single compact moment representation.
The sequence starts at physical time one, so the representing measure is finite.
-/
noncomputable section
namespace WilsonPair
open MeasureTheory YangMills
abbrev Interval := Set.Icc (0 : ℝ) 1

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {u : T.Tag}

def Moments (T : Hierarchy C) (u : T.Tag) : Prop :=
  ∀ i : T.Character, ∃ μ : Measure Interval, IsFiniteMeasure μ ∧
    ∀ j : ℕ, (sample T (some i) u j).re = ∫ x, (x : ℝ)^j ∂μ

private lemma moment_int (μ : Measure Interval) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun x : Interval => (x : ℝ)^n) μ :=
  (continuous_subtype_val.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def wt (n : ℕ) (x : Interval) := (x : ℝ)^n * (1 - (x : ℝ))^2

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

theorem Moments.shape (h : Moments T u) : Shape T u := by
  have step (i : T.Character) : ∃ μ : Measure Interval, IsFiniteMeasure μ ∧
      ∀ n : ℕ, D T u i n = ∫ x, wt n x ∂μ := by
    obtain ⟨μ, hf, he⟩ := h i
    refine ⟨μ, hf, fun n => ?_⟩
    unfold D diff
    simp only [Complex.sub_re, he]
    have hi := moment_int μ
    rw [← integral_sub (hi n) (hi (n+1)), ← integral_sub (hi (n+1)) (hi (n+2))]
    refine (integral_sub ((hi n).sub (hi (n+1))) ((hi (n+1)).sub (hi (n+2)))).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.sub_apply, wt, pow_succ]
    ring
  constructor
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

theorem Moments.bound (h : Moments T u) (hr : T.Reconstructed) (n : ℕ) :
    (((n : ℝ) + 1) * (n + 2) / 2) * (diff (sample T none u) n).re ≤
      (sample T none u 0).re := by
  apply averaged_polynomial hr h.shape
  · intro i j
    obtain ⟨μ, _, hμ⟩ := h i
    rw [hμ]
    exact integral_nonneg fun x => pow_nonneg x.property.1 _
  · intro i j
    obtain ⟨μ, hf, hμ⟩ := h i
    rw [hμ, hμ]
    apply integral_mono (moment_int μ _) (moment_int μ _)
    intro x
    change (x : ℝ)^(j+1) ≤ (x : ℝ)^j
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg x.property.1 _) x.property.2

/-- A finite lattice need only control the indicated initial interval, before
the midpoint of the periodic cylinder. The last two samples are at j=n+1,n+2. -/
theorem finite_window (A : ℕ → ℝ) (n : ℕ) (ha : 0 ≤ A (n+1)) (hm : A (n+2) ≤ A (n+1))
    (hd : ∀ j ≤ n, (A n - A (n+1)) - (A (n+1) - A (n+2)) ≤
      (A j - A (j+1)) - (A (j+1) - A (j+2))) :
    (((n:ℝ)+1)*(n+2)/2) * ((A n - A (n+1)) - (A (n+1) - A (n+2))) ≤ A 0 := by
  have h : (∑ j ∈ Finset.range (n+1), (j + 1 : ℝ) *
      ((A j - A (j+1)) - (A (j+1) - A (j+2)))) ≤ A 0 := by
    rw [telescope]
    exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hm))).trans
      (sub_le_self _ ha)
  rw [← triangular, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) h
  intro j hj
  exact mul_le_mul_of_nonneg_left (hd _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (by positivity)

end WilsonPair
