import ChargeWindow

/-! Spatial averaging in Schwartz space.

A continuous Schwartz-valued function on a closed ball admits an integral
tested against every continuous linear functional. We construct it by
compactness of the closed convex hull and finite-dimensional averaging.
The spatial profile of the averaged test can then be read off at any time
where the temporal factor is nonzero. -/
noncomputable section
namespace StressGap

open YangMills MeasureTheory Set Metric
open scoped ContDiff

private abbrev Functional := YangMills.TestFunction →L[ℂ] ℂ

/-- A weak integral in the Schwartz space itself. -/
theorem spatial_test_integral (F : Space → YangMills.TestFunction) (hF : Continuous F)
    (R : ℝ) (hR : 0 < R) :
    ∃ q : YangMills.TestFunction, ∀ Λ : YangMills.TestFunction →L[ℂ] ℂ,
      (∫ x in closedBall (0 : Space) R, Λ (F x)) = Λ q := by
  classical
  have : CompleteSpace YangMills.TestFunction := schwartz_complete
  let B := closedBall (0 : Space) R
  have hB : IsCompact B := isCompact_closedBall _ _
  have h0 : volume B ≠ 0 := (measure_closedBall_pos volume _ hR).ne'
  have ht : volume B ≠ ⊤ := hB.measure_lt_top.ne
  let K := closure (convexHull ℝ (F '' B))
  have hk : IsCompact K := (hB.image hF).totallyBounded.convexHull.closure.isCompact_of_isClosed
    isClosed_closure
  have hc : Convex ℝ K := (convex_convexHull ℝ _).closure
  let t (Λ : Functional) := {q : YangMills.TestFunction |
    (∫ x in B, Λ (F x)) = Λ (volume.real B • q)}
  have htcl (Λ : Functional) : IsClosed (t Λ) := isClosed_eq continuous_const
    (Λ.continuous.comp (continuous_id.const_smul (volume.real B)))
  have hfin (u : Finset Functional) : (K ∩ ⋂ Λ ∈ u, t Λ).Nonempty := by
    let E : YangMills.TestFunction →L[ℂ] (u → ℂ) := ContinuousLinearMap.pi fun i => i.val
    have he : Convex ℝ (E '' K) := hc.linear_image (E.restrictScalars ℝ).toLinearMap
    have hf : IntegrableOn (fun x => E (F x)) B :=
      (E.continuous.comp hF).continuousOn.integrableOn_compact hB
    have ha : (⨍ x in B, E (F x)) ∈ E '' K := by
      refine he.set_average_mem (hk.image E.continuous).isClosed h0 ht ?_ hf
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      exact ⟨F x, subset_closure (subset_convexHull ℝ _ ⟨x, hx, rfl⟩), rfl⟩
    obtain ⟨q, hq, heq⟩ := ha
    refine ⟨q, hq, ?_⟩
    simp only [mem_iInter]
    intro Λ hΛ
    let i : u := ⟨Λ, hΛ⟩
    let ev : (u → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    change (∫ x in B, ev (E (F x))) = ev (E (volume.real B • q))
    rw [ev.integral_comp_comm hf, E.map_smul_of_tower, heq, measure_smul_setAverage _ ht]
  obtain ⟨q, _, hq⟩ := hk.inter_iInter_nonempty t htcl hfin
  exact ⟨volume.real B • q, fun Λ => mem_iInter.mp hq Λ⟩

private def evTest (y : Spacetime) : Functional :=
  (BoundedContinuousFunction.evalCLM ℂ y).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ Spacetime ℂ)

private def profile (g : SchwartzMap Space ℂ) (R : ℝ) (y : Space) : ℂ :=
  ∫ x in closedBall (0 : Space) R, g (y - x)

private lemma profile_one (g : SchwartzMap Space ℂ) (gi : (∫ y, g y) = 1)
    {M R : ℝ} (hM : ∀ y ∈ tsupport g, ‖y‖ ≤ M) (y : Space) (hy : ‖y‖ + M ≤ R) :
    profile g R y = 1 := by
  unfold profile
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub_left_eq_self, gi]
  intro x hx
  by_contra h
  apply hx
  rw [mem_closedBall, dist_zero_right]
  have hb := hM _ (subset_tsupport g h)
  have hb' := norm_sub_le y (y-x)
  rw [sub_sub_cancel] at hb'
  linarith

private lemma profile_compact (g : SchwartzMap Space ℂ) (hg : HasCompactSupport ⇑g) (R : ℝ) :
    HasCompactSupport (profile g R) := by
  obtain ⟨M, hM⟩ := hg.isBounded.exists_norm_le
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space) (M+R))
  intro y hy
  unfold profile
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  by_contra h
  apply hy
  rw [mem_closedBall, dist_zero_right] at hx ⊢
  have hb := hM _ (subset_tsupport g h)
  have hb' := norm_add_le (y-x) x
  rw [sub_add_cancel] at hb'
  linarith

private lemma profile_smooth (g : SchwartzMap Space ℂ) (R s : ℝ)
    (h : SchwartzMap ℝ ℂ) (hi : (∫ t, h t) = 1)
    (q : YangMills.TestFunction) (hq : ∀ y,
      q y = profile g R (spatial y) * h (YangMills.time y - s)) :
    ContDiff ℝ ∞ (profile g R) := by
  obtain ⟨t, ht⟩ : ∃ t, h t ≠ 0 := by
    by_contra! he
    simp [he] at hi
  let j (x : Space) := join (t+s,x)
  have hj : ContDiff ℝ ∞ j := by
    rw [contDiff_euclidean]
    intro i
    cases i using Fin.lastCases with
    | last => simp only [j, join, WithLp.ofLp_toLp, Fin.snoc_last]; exact contDiff_const
    | cast i =>
      simp only [j, join, WithLp.ofLp_toLp, Fin.snoc_castSucc]
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : SpaceAxis => ℝ) i).contDiff
  have he : profile g R = fun x => q (j x) / h t := by
    funext x
    rw [hq, show j x = join (t+s,x) by rfl, spatial_join, time_join]
    simp [ht]
  rw [he]
  exact (q.smooth'.comp hj).div_const _


/-- A bounded slab misses every causal cone from a compact set once the
spatial radius is sufficiently large. -/
private lemma slab_radius (X : Set Spacetime) (hX : IsCompact X)
    (h : SchwartzMap ℝ ℂ) (hh : HasCompactSupport ⇑h) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : Spacetime, YangMills.time y ∈ tsupport h →
      spatial y ∉ ball (0 : Space) r → ∀ z ∈ X, y - z ∈ spacelike := by
  obtain ⟨B, hb⟩ := hX.isBounded.exists_norm_le
  obtain ⟨M, hm⟩ := hh.isBounded.exists_norm_le
  refine ⟨max 1 (M + 2*B + 1), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro y hy hys z hz
  rw [mem_ball, dist_zero_right, not_lt] at hys
  have hty := hm _ hy
  rw [Real.norm_eq_abs] at hty
  have htz := (time_abs_le z).trans (hb _ hz)
  have hsz := (norm_spatial_le z).trans (hb _ hz)
  have hs := norm_add_le (spatial y - spatial z) (spatial z)
  rw [sub_add_cancel] at hs
  have hlt : |YangMills.time (y-z)| < ‖spatial (y-z)‖ := by
    rw [time_sub, spatial_sub]
    exact (abs_sub _ _).trans_lt (by linarith [(le_max_right _ _).trans hys])
  change YangMills.time (y-z) ^ 2 - ‖spatial (y-z)‖ ^ 2 < 0
  rw [← sq_abs]
  exact sub_neg.mpr (pow_lt_pow_left₀ hlt (abs_nonneg _) (by decide))

/-- Finite-ball averaging constructs a compact charge test. Only the spatial
translates detected by the given functional must have bounded support. -/
theorem product_average (h : SchwartzMap ℝ ℂ) (g : SchwartzMap Space ℂ)
    (hh : HasCompactSupport ⇑h) (hr : ∀ t, ((h t).re : ℂ) = h t)
    (hi : (∫ t, h t) = 1) (hg : HasCompactSupport ⇑g)
    (gi : (∫ y, g y) = 1) (f : YangMills.TestFunction)
    (hf : ∀ y, f y = g (spatial y) * h (YangMills.time y)) : AdmitsSpatialAverage f := by
  intro X hX s Λ hΛ
  let hs := SchwartzMap.compSubConstCLM ℂ s h
  have hhs : HasCompactSupport ⇑hs := hh.comp_homeomorph (Homeomorph.subRight s)
  obtain ⟨r, hrpos, hslab⟩ := slab_radius X hX hs hhs
  obtain ⟨M, hM⟩ := hg.isBounded.exists_norm_le
  obtain ⟨P, hP⟩ := hΛ.isBounded.exists_norm_le
  let R := max 1 (max P (r + M))
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hPR : P ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hMR : r + M ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  let F := fun x : Space => SchwartzMap.compSubConstCLM ℂ (join (s,x)) f
  have hF : Continuous F :=
    (translate_continuous f).comp (continuous_join.comp (continuous_const.prodMk continuous_id))
  obtain ⟨q, hq⟩ := spatial_test_integral F hF R hR
  have hprofile (y : Spacetime) :
      q y = profile g R (spatial y) * h (YangMills.time y - s) := by
    change evTest y q = _
    rw [← hq (evTest y)]
    change (∫ x in closedBall (0 : Space) R, f (y - join (s,x))) = _
    simp only [hf, spatial_sub, time_sub, spatial_join, time_join, profile, integral_mul_const]
  have hsc := profile_compact g hg R
  let c := hsc.toSchwartzMap (profile_smooth g R s h hi q hprofile)
  refine ⟨q, ⟨hX, hs, hhs, fun t => hr (t-s), ?_, c, hsc,
    ⟨0, r, hrpos, ?_, hslab⟩, hprofile⟩, ?_⟩
  · change (∫ t, h (t-s)) = 1
    rw [integral_sub_right_eq_self, hi]
  · intro y hy
    rw [mem_ball, dist_zero_right] at hy
    exact profile_one g gi hM y (by linarith)
  · rw [← hq Λ]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra h
    apply hx
    rw [mem_closedBall, dist_zero_right]
    exact (hP x (subset_tsupport _ h)).trans hPR

end StressGap
