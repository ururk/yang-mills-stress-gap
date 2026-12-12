import WardLetter

/-! # Translation in the Schwartz topology

For each seminorm, use a weighted mean value estimate twice. The first
estimate gives Lipschitz continuity of all translated jets. Applied to
the derivative test, this controls the remainder of every difference quotient.
-/
noncomputable section
namespace StressGap
open YangMills Filter Set Metric
open scoped Topology ContDiff

variable {H : HilbertSpace} {L : FieldLabels}

private lemma smooth_jet (f : YangMills.TestFunction) (n : ℕ) :
    ContDiff ℝ 2 (iteratedFDeriv ℝ n f) :=
  (f.smooth (2 + n)).iteratedFDeriv_right (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Interchange the time derivative with all Fréchet derivatives. -/
private lemma jet_direction (f : YangMills.TestFunction) (e : Spacetime) (n : ℕ)
    (x : Spacetime) :
    iteratedFDeriv ℝ n (fun y => fderiv ℝ f y e) x =
      fderiv ℝ (iteratedFDeriv ℝ n f) x e := by
  induction n generalizing x with
  | zero =>
    ext1 m
    rw [iteratedFDeriv_zero_apply]
    have he := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := ⇑f) (x := x)
      (n := 0) (Fin.cons e m)
    simpa [iteratedFDeriv_one_apply] using he
  | succ n ih =>
    have hd : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) x :=
      ((smooth_jet f n).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hsym : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ n f) x :=
      (smooth_jet f n).contDiffAt.isSymmSndFDerivAt (by simp)
    ext1 m
    rw [iteratedFDeriv_succ_apply_left, funext ih,
      fderiv_clm_apply hd (differentiableAt_const e)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    let U : (Spacetime →L[ℝ] Spacetime [×n]→L[ℝ] ℂ) ≃ₗᵢ[ℝ] Spacetime [×(n+1)]→L[ℝ] ℂ :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Spacetime) ℂ).symm
    have hu := LinearIsometryEquiv.comp_fderiv (𝕜 := ℝ) U
      (f := fderiv ℝ (iteratedFDeriv ℝ n f)) (x := x)
    rw [hsym (m 0) e]
    exact (congrArg (fun A => (A e) m) hu).symm

private lemma along_norm (t : ℝ) : ‖along t‖ = |t| := by simp [along, Real.norm_eq_abs]

private lemma along_deriv (t : ℝ) : HasDerivAt along (along 1) t := by
  have he : along = fun s : ℝ => s • along 1 := by
    funext s
    ext i
    by_cases hi : i = timeAxis <;> simp [along, hi]
  rw [he]
  simpa using (hasDerivAt_id' t).smul_const (along 1)

private lemma shift_jet_deriv (f df : YangMills.TestFunction)
    (hd : ∀ x, df x = -Maxwell.partialD timeAxis (fun y => f y) x)
    (n : ℕ) (x : Spacetime) (s : ℝ) :
    HasDerivAt (fun t => iteratedFDeriv ℝ n f (x - along t))
      (iteratedFDeriv ℝ n df (x - along s)) s := by
  have he : (df : Spacetime → ℂ) = -(fun y => fderiv ℝ f y (along 1)) := funext hd
  rw [he, iteratedFDeriv_neg_apply, jet_direction]
  have hf := ((smooth_jet f n).differentiable (by norm_num) (x - along s)).hasFDerivAt
  simpa only [Function.comp_def, map_neg] using hf.comp_hasDerivAt s ((along_deriv s).const_sub x)

private lemma jet_lipschitz (f : YangMills.TestFunction) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Spacetime) (s : ℝ), |s| ≤ 1 →
      ‖x‖^k * ‖iteratedFDeriv ℝ n f (x - along s) - iteratedFDeriv ℝ n f x‖ ≤ C * |s| := by
  let C := (2 : ℝ)^k * (Finset.Iic (k, n+1)).sup (schwartzSeminormFamily ℝ Spacetime ℂ) f
  have hC : 0 ≤ C := mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨C, hC, ?_⟩
  intro x s hs
  let G := ‖x‖^k • iteratedFDeriv ℝ n f
  have hG (y : Spacetime) := (((smooth_jet f n).differentiable
    (by norm_num) y).hasFDerivAt.const_smul (‖x‖^k))
  have hb (y : Spacetime) (hy : y ∈ closedBall x 1) : ‖fderiv ℝ G y‖ ≤ C := by
    unfold G
    rw [(hG y).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hC ?_
    intro v
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v)
      (by positivity : 0 ≤ ‖x‖^k)).trans
    rw [← mul_assoc, norm_fderiv_iteratedFDeriv]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hx : ‖x‖ ≤ 1 + ‖y‖ := by
      rw [mem_closedBall, dist_comm, dist_eq_norm] at hy
      exact sub_le_iff_le_add.mp ((norm_sub_norm_le x y).trans hy)
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx k)
      (norm_nonneg _)).trans
    exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n + 1)) le_rfl le_rfl f y
  have hs' : x - along s ∈ closedBall x 1 := by
    simpa [mem_closedBall, dist_eq_norm, along_norm] using hs
  have ht := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hG y).differentiableAt) hb (mem_closedBall_self (by norm_num)) hs'
  simpa only [G, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ‖x‖^k),
    sub_right_comm x (along s), sub_self, zero_sub, norm_neg, along_norm] using ht

private lemma slope_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} {c C t : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (ht : t ≠ 0)
    (hd : ∀ s, HasDerivAt g (g' s) s)
    (hb : ∀ s, |s| ≤ |t| → c * ‖g' s - g' 0‖ ≤ C * |s|) :
    c * ‖t⁻¹ • (g t - g 0) - g' 0‖ ≤ C * |t| := by
  let G := fun s => c • (g s - s • g' 0)
  have hg (s : ℝ) : HasDerivAt G (c • (g' s - g' 0)) s := by
    have h₁ : HasDerivAt (fun y : ℝ => y • g' 0) (g' 0) s := by
      simpa using (hasDerivAt_id' s).smul_const (g' 0)
    exact ((hd s).sub h₁).const_smul c
  have hs (s : ℝ) (hs : s ∈ closedBall (0 : ℝ) |t|) :
      ‖c • (g' s - g' 0)‖ ≤ C * |t| := by
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact (hb s hs).trans (mul_le_mul_of_nonneg_left hs hC)
  have hi := (convex_closedBall (0 : ℝ) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun s => c • (g' s - g' 0)) (fun s _ => (hg s).hasDerivWithinAt) hs
    (mem_closedBall_self (abs_nonneg _)) (show t ∈ closedBall (0 : ℝ) |t| by simp)
  simp only [G, zero_smul, sub_zero, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc] at hi
  rw [show t⁻¹ • (g t - g 0) - g' 0 =
      t⁻¹ • (g t - t • g' 0 - g 0) by
        rw [sub_right_comm, smul_sub _ (g t - g 0), inv_smul_smul₀ ht],
    norm_smul, Real.norm_eq_abs, abs_inv, mul_left_comm c, inv_mul_le_iff₀ (abs_pos.mpr ht)]
  exact hi.trans_eq (mul_comm _ _)

private lemma shift_jet_sub (T : WightmanTheory H L) (m : YangMills.TestFunction)
    (t : ℝ) (n : ℕ) (x : Spacetime) :
    iteratedFDeriv ℝ n ⇑(shiftTest T t m - m) x =
      iteratedFDeriv ℝ n m (x - along t) - iteratedFDeriv ℝ n m x := by
  rw [FunLike.coe_sub, iteratedFDeriv_sub_apply ((shiftTest T t m).smooth _).contDiffAt
    (m.smooth _).contDiffAt, show (shiftTest T t m : Spacetime → ℂ) =
      (fun y => m (y - along t)) from funext (shiftTest_apply T t m),
    iteratedFDeriv_comp_sub]

theorem shiftTest_continuousAt (T : WightmanTheory H L) (m : YangMills.TestFunction) :
    ContinuousAt (fun t => shiftTest T t m) 0 := by
  change Tendsto (fun t => shiftTest T t m) (𝓝 0) (𝓝 (shiftTest T 0 m))
  rw [shiftTest_zero, (schwartz_withSeminorms ℝ Spacetime ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  obtain ⟨C, hC, hb⟩ := jet_lipschitz m k n
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 := continuous_abs.continuousAt.eventually
    (gt_mem_nhds (by simp))
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, C * |t| < ε :=
    (continuous_const.mul continuous_abs).continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [h1, h2] with t ht ht'
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) ?_) ht'
  intro x
  rw [shift_jet_sub]
  exact hb x t ht.le

theorem shiftTest_slope (T : WightmanTheory H L) (m dm : YangMills.TestFunction)
    (hd : ∀ x, dm x = -Maxwell.partialD timeAxis (fun y => m y) x) :
    Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (shiftTest T t m - m)) (𝓝[≠] 0) (𝓝 dm) := by
  have he (t : ℝ) : ((t⁻¹ : ℝ) : ℂ) • (shiftTest T t m - m) =
      (t⁻¹ : ℝ) • (shiftTest T t m - m) := by
    ext1 x
    simp
  simp_rw [he]
  rw [(schwartz_withSeminorms ℝ Spacetime ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  obtain ⟨C, hC, hb⟩ := jet_lipschitz dm k n
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 := continuous_abs.continuousAt.eventually
    (gt_mem_nhds (by simp))
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, C * |t| < ε :=
    (continuous_const.mul continuous_abs).continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht ht' hn
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) ?_) ht'
  intro x
  rw [FunLike.coe_sub, iteratedFDeriv_sub_apply
      (((t⁻¹ : ℝ) • (shiftTest T t m - m)).smooth _).contDiffAt (dm.smooth _).contDiffAt,
    FunLike.coe_smul, iteratedFDeriv_const_smul_apply ((shiftTest T t m - m).smooth _).contDiffAt,
    shift_jet_sub]
  have hg (s : ℝ) (hs : |s| ≤ |t|) :
      ‖x‖^k * ‖iteratedFDeriv ℝ n dm (x - along s) - iteratedFDeriv ℝ n dm (x - along 0)‖ ≤
        C * |s| := by
    rw [along_zero, sub_zero]
    exact hb x s (hs.trans ht.le)
  simpa only [along_zero, sub_zero] using slope_bound
    (g := fun s => iteratedFDeriv ℝ n m (x - along s))
    (g' := fun s => iteratedFDeriv ℝ n dm (x - along s))
    (by positivity : 0 ≤ ‖x‖^k) hC (show t ≠ 0 from hn) (shift_jet_deriv m dm hd n x) hg

end StressGap
