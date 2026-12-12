import Mathlib

/-! Density of compactly supported smooth functions in Schwartz space.
A fixed cutoff is dilated to radius R. In every Schwartz seminorm the error is
bounded by a constant times R⁻¹ by spending one extra power of the weight. -/

noncomputable section
namespace StressGap

open Filter Set SchwartzMap
open scoped Topology ContDiff SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [HasContDiffBump E]

private def bump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def cutoffError (x : E) : ℝ := bump E x - 1

omit [FiniteDimensional ℝ E] in
private lemma cutoffError_smooth : ContDiff ℝ ∞ (cutoffError : E → ℝ) :=
  (bump E).contDiff.sub contDiff_const

private lemma cutoffError_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun z : E => cutoffError (R⁻¹ • z)) x‖ ≤ C := by
  let b := bump E
  let B := b.hasCompactSupport.toSchwartzMap b.contDiff
  refine ⟨SchwartzMap.seminorm ℝ 0 j B + 1, by positivity, ?_⟩
  intro R hR x
  have hi : ‖R⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hR
  have h0 : ContDiff ℝ j (cutoffError : E → ℝ) :=
    cutoffError_smooth.of_le (mod_cast le_top)
  rw [iteratedFDeriv_comp_const_smul R⁻¹ h0, norm_smul, norm_pow]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hi)).trans ?_
  change ‖iteratedFDeriv ℝ j (⇑b - fun _ => (1 : ℝ)) (R⁻¹ • x)‖ ≤ _
  rw [iteratedFDeriv_sub b.contDiff contDiff_const, Pi.sub_apply]
  refine (norm_sub_le _ _).trans (add_le_add
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ B j _) ?_)
  cases j with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ j => simp [iteratedFDeriv_succ_const]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def err (f : 𝓢(E, F)) (R : ℝ) (x : E) : F :=
  cutoffError (R⁻¹ • x) • f x

private lemma err_bound (f : 𝓢(E, F)) (k j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : E,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (err f R) x‖ ≤ M := by
  choose C hc hC using (cutoffError_bound (E := E))
  refine ⟨∑ i ∈ Finset.range (j+1),
      (j.choose i : ℝ) * C i * SchwartzMap.seminorm ℝ k (j-i) f, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by positivity) (hc i)) (apply_nonneg _ _)
  intro R hR x
  have hs : ContDiff ℝ ∞ (fun z : E => cutoffError (R⁻¹ • z)) :=
    cutoffError_smooth.comp (contDiff_const.smul contDiff_id)
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_smul_le hs (f.smooth ⊤) x (n := j) (mod_cast le_top))
    (by positivity : 0 ≤ ‖x‖ ^ k)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, mul_comm (‖x‖ ^ k), mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hC i R hR x) (by positivity))
    (SchwartzMap.le_seminorm ℝ k (j-i) f x) (by positivity)
    (mul_nonneg (by positivity) (hc i))

omit [FiniteDimensional ℝ E] in
private lemma err_zero (f : 𝓢(E, F)) (R : ℝ) (hR : 1 ≤ R) (x : E)
    (hx : ‖x‖ < R) (j : ℕ) : iteratedFDeriv ℝ j (err f R) x = 0 := by
  have hpos : 0 < R := by linarith
  have he : err f R =ᶠ[𝓝 x] (0 : E → F) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    have hm : R⁻¹ • y ∈ Metric.closedBall (0 : E) (bump E).rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (inv_mul_le_iff₀ hpos).mpr (by simpa [bump] using le_of_lt hy)
    simp [err, cutoffError, (bump E).one_of_mem_closedBall hm]
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero]
  rfl

private lemma trunc_exists (f : 𝓢(E, F)) (R : ℝ) (hR : 1 ≤ R) :
    ∃ g : 𝓢(E, F), HasCompactSupport ⇑g ∧ ⇑(g - f) = err f R := by
  let b := fun z : E => bump E (R⁻¹ • z)
  have hb : HasCompactSupport b := (bump E).hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero R⁻¹ (by positivity))
  have hs : ContDiff ℝ ∞ b :=
    (bump E).contDiff.comp (contDiff_const.smul contDiff_id)
  have hg : HasCompactSupport (b • ⇑f) := hb.smul_right
  refine ⟨hg.toSchwartzMap (hs.smul (f.smooth ⊤)), hg, ?_⟩
  funext x
  change b x • f x - f x = (b x - 1) • f x
  rw [sub_smul, one_smul]

/-- Compactly supported Schwartz maps are dense in the Schwartz topology. -/
theorem compact_schwartz_dense :
    Dense {f : 𝓢(E, F) | HasCompactSupport ⇑f} := by
  intro f
  have ha (R : ℝ) : ∃ g : 𝓢(E, F), HasCompactSupport ⇑g ∧
      (1 ≤ R → ⇑(g - f) = err f R) := by
    by_cases hR : 1 ≤ R
    · obtain ⟨g, hg, he⟩ := trunc_exists f R hR
      exact ⟨g, hg, fun _ => he⟩
    · exact ⟨0, HasCompactSupport.zero, fun h => (hR h).elim⟩
  choose g hg he using ha
  suffices ht : Tendsto g atTop (𝓝 f) from
    mem_closure_of_tendsto ht (Eventually.of_forall hg)
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k,j⟩ ε hε
  obtain ⟨M, hM, hm⟩ := err_bound f (k+1) j
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_gt_atTop (M / ε)] with R hR hR'
  have hpos : 0 < R := by linarith
  have hlt : M / R < ε := by rw [div_lt_iff₀ hpos, mul_comm]; exact (div_lt_iff₀ hε).mp hR'
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k j (g R - f)
    (by positivity : 0 ≤ M / R) ?_) hlt
  intro x
  rw [he R hR]
  by_cases hx : ‖x‖ < R
  · rw [err_zero f R hR x hx j, norm_zero, mul_zero]
    positivity
  rw [le_div_iff₀ hpos]
  calc
    _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (err f R) x‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_left (le_of_not_gt hx) (by positivity)
    _ ≤ M := by rw [mul_right_comm, ← pow_succ]; exact hm R hR x

end StressGap
