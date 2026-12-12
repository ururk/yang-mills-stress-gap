import Frequency

/-! Smooth frequency cutoffs with bounds independent of the centre of each transition. -/

open Set Filter
open scoped Topology ContDiff

noncomputable section
namespace StressGap

private def ramp (δ x : ℝ) : ℝ := Real.smoothTransition (x / δ)

private lemma ramp_zero {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ 0) : ramp δ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hδ.le)

private lemma ramp_one {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : ramp δ x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by simpa))

private lemma ramp_smooth (δ : ℝ) : ContDiff ℝ ∞ (ramp δ) := by
  unfold ramp
  exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)

def cut (δ r : ℝ) (x : ℝ) : ℝ :=
  ramp δ (x - (r - 2*δ)) + ramp δ ((2*δ - r) - x)

theorem cut_one {δ r x : ℝ} (hδ : 0 < δ) (hr : 2*δ ≤ r) (hx : r - δ ≤ |x|) :
    cut δ r x = 1 := by
  unfold cut
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    rw [ramp_one hδ (by linarith), ramp_zero hδ (by linarith), add_zero]
  · rw [abs_of_nonpos h] at hx
    rw [ramp_zero hδ (by linarith), ramp_one hδ (by linarith), zero_add]

theorem cut_zero {δ r x : ℝ} (hδ : 0 < δ) (hx : |x| < r - 2*δ) :
    cut δ r =ᶠ[𝓝 x] (fun _ => 0) := by
  have hneigh : ∀ᶠ y in 𝓝 x, |y| < r - 2*δ := continuousAt_id.abs.eventually (gt_mem_nhds hx)
  filter_upwards [hneigh] with y hy
  obtain ⟨hl, hu⟩ := abs_lt.mp hy
  rw [cut, ramp_zero hδ (by linarith), ramp_zero hδ (by linarith), zero_add]

theorem cut_smooth {δ : ℝ} (_hδ : 0 < δ) (r : ℝ) : ContDiff ℝ ∞ (cut δ r) :=
  ((ramp_smooth δ).comp (contDiff_id.sub contDiff_const)).add
    ((ramp_smooth δ).comp (contDiff_const.sub contDiff_id))

private lemma ramp_bound {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv j (ramp δ) x| ≤ C := by
  have hc := (ramp_smooth δ).continuous_iteratedDeriv j (mod_cast le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := δ)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 1, le_trans zero_le_one (le_max_right _ _), fun x => ?_⟩
  by_cases hx : x ∈ Icc 0 δ
  · rw [← Real.norm_eq_abs]
    exact (hM x hx).trans (le_max_left _ _)
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hl | hr
  · have he : ramp δ =ᶠ[𝓝 x] (fun _ => 0) :=
      (gt_mem_nhds hl : ∀ᶠ y in 𝓝 x, y < 0).mono fun _ hy => ramp_zero hδ hy.le
    rw [he.iteratedDeriv_eq j, iteratedDeriv_const]
    simp only [ite_self, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)
  · have he : ramp δ =ᶠ[𝓝 x] (fun _ => 1) :=
      (lt_mem_nhds hr : ∀ᶠ y in 𝓝 x, δ < y).mono fun _ hy => ramp_one hδ hy.le
    rw [he.iteratedDeriv_eq j, iteratedDeriv_const]
    split <;> simp

theorem cut_uniform {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r x : ℝ, |iteratedDeriv j (cut δ r) x| ≤ C := by
  obtain ⟨M, hM, hb⟩ := ramp_bound hδ j
  refine ⟨M + M, by positivity, fun r x => ?_⟩
  have hl : ContDiff ℝ j (fun y => ramp δ (y - (r - 2*δ))) :=
    ((ramp_smooth δ).comp (contDiff_id.sub contDiff_const)).of_le (mod_cast le_top)
  have hr : ContDiff ℝ j (fun y => ramp δ ((2*δ - r) - y)) :=
    ((ramp_smooth δ).comp (contDiff_const.sub contDiff_id)).of_le (mod_cast le_top)
  unfold cut
  rw [iteratedDeriv_fun_add hl.contDiffAt hr.contDiffAt, iteratedDeriv_comp_sub_const,
    iteratedDeriv_comp_const_sub]
  refine (abs_add_le _ _).trans (add_le_add (hb _) ?_)
  simp only [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hb _

theorem cut_rapid {δ : ℝ} (hδ : 0 < δ) (r : ℝ) {f : ℝ → ℝ} (hf : Rapid f) :
    Rapid (cut δ r * f) := by
  refine ⟨(cut_smooth hδ r).mul hf.1, fun k j => ?_⟩
  choose C hC hcut using cut_uniform hδ
  choose D hD using hf.2 k
  refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * C i * D (j-i), fun x => ?_⟩
  have hu : ContDiff ℝ j (cut δ r) := (cut_smooth hδ r).of_le (mod_cast le_top)
  have hv : ContDiff ℝ j f := hf.1.of_le (mod_cast le_top)
  rw [iteratedDeriv_mul hu.contDiffAt hv.contDiffAt]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_mul, Nat.abs_cast, mul_left_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hcut i r x) (by positivity))
    (hD (j-i) x) (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hC i))

end StressGap
