import BondDifference

/-! At the scale of a packing by n translates the Haar mean of a
continuous tent is bounded by the reciprocal of n. -/
noncomputable section
namespace Bond
open MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut

def tent (k t : ℝ) := max 0 (1 - k*t)

theorem tent_cont (k : ℝ) : Continuous (tent k) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))

theorem tent_bounds {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    0 ≤ tent k t ∧ tent k t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (mul_nonneg hk ht))⟩

private theorem tent_support {c n t : ℝ} (hc : 0 < c) (hn : 0 < n)
    (ht : tent (c⁻¹ * n^2) t ≠ 0) : t < c / n^2 := by
  apply (lt_div_iff₀ (pow_pos hn 2)).mpr
  by_contra! h
  have he : 1 ≤ c⁻¹ * n^2 * t := by
    rw [mul_assoc, mul_comm (n^2), le_inv_mul_iff₀ hc, mul_one]
    exact h
  exact ht (max_eq_left (sub_nonpos.mpr he))

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

private theorem tent_average {c : ℝ} (hc : 0 < c) (n : ℕ+) (y : Fin n.val → g.image)
    (hy : ∀ v : g.image, ∀ j k, Mirror.w (y j * v) < c / (n.val:ℝ)^2 →
      Mirror.w (y k * v) < c / (n.val:ℝ)^2 → j = k) :
    (∫ v, tent (c⁻¹ * (n.val:ℝ)^2) (Mirror.w v) ∂μ) ≤ 1 / (n.val:ℝ) := by
  let F (v : g.image) := tent (c⁻¹ * (n.val:ℝ)^2) (Mirror.w v)
  have ht : Continuous (fun u : g.image => u.val.val) := continuous_id.subtype_val.subtype_val
  have hw : Continuous (Mirror.w (g:=g)) :=
    continuous_const.sub ((Complex.continuous_re.comp ht.matrix_trace).div_const _)
  have hf : Continuous F := (tent_cont _).comp hw
  have hi (j) : Integrable (fun v => F (y j * v)) μ :=
    (hf.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn : 0 < (n.val:ℝ) := by exact_mod_cast n.property
  have hs (v : g.image) : (∑ j, F (y j * v)) ≤ 1 := by
    by_cases h : ∃ j, F (y j * v) ≠ 0
    · obtain ⟨j, hj⟩ := h
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) ?_]
      · exact (tent_bounds (by positivity) (Mirror.w_nonneg _)).2
      · intro k _ hk
        by_contra hne
        exact hk (hy v k j (tent_support hc hn hne) (tent_support hc hn hj))
    · push Not at h
      simp only [h, Finset.sum_const_zero, zero_le_one]
  rw [le_div_iff₀ hn, mul_comm]
  calc
    _ = ∑ _ : Fin n.val, ∫ v, F v ∂μ := by simp [F]
    _ = ∑ j, ∫ v, F (y j * v) ∂μ := Finset.sum_congr rfl fun j _ =>
      (integral_mul_left_eq_self F (y j)).symm
    _ = ∫ v, ∑ j, F (y j * v) ∂μ := (integral_finsetSum _ (fun j _ => hi j)).symm
    _ ≤ ∫ _ : g.image, (1:ℝ) ∂μ :=
      integral_mono (integrable_finsetSum _ (fun j _ => hi j)) (integrable_const _) hs
    _ = _ := by simp

theorem tent_haar (hg : g.IsSimple) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ+,
      (∫ v, tent (C * (n.val:ℝ)^2) (Mirror.w v) ∂μ) ≤ 1 / (n.val:ℝ) := by
  obtain ⟨c, hc, h⟩ := packing hg
  refine ⟨c⁻¹, inv_pos.mpr hc, fun n => ?_⟩
  obtain ⟨y, hy⟩ := h n
  exact tent_average μ hc n y hy

end Bond
