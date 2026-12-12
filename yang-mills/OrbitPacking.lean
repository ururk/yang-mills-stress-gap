import OrbitBall

/-! A uniform lower bound on small group neighborhoods. Average ambient
balls over all group elements, then bound each section by a translate of
the neighborhood of the identity. -/
noncomputable section
namespace Orbit
open MeasureTheory Metric
open YangMills (GaugeGroup)
open scoped WilsonCut Matrix.Norms.L2Operator

private theorem volume_compare {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → E) (hf : Continuous f)
    (hu : ∀ x, ‖f x‖ = 1) {r m : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hb : ∀ y, μ.real {x | dist y (f x) ≤ r} ≤ m) :
    r ^ Module.finrank ℝ E ≤ 2 ^ Module.finrank ℝ E * m := by
  let ν : Measure E := Measure.addHaar
  let ρ := ν.restrict (closedBall 0 2)
  have hρ : IsFiniteMeasure ρ :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0:E) 2).measure_lt_top.ne
  let A : Set (X × E) := {p | dist p.2 (f p.1) ≤ r}
  have hA : MeasurableSet A :=
    (isClosed_le (continuous_snd.dist (hf.comp continuous_fst)) continuous_const).measurableSet
  let F := A.indicator (1 : X × E → ℝ)
  have hi : Integrable F (μ.prod ρ) := (integrable_const _).indicator hA
  have he (x : X) : (∫ y, F (x,y) ∂ρ) =
      r ^ Module.finrank ℝ E * ν.real (ball 0 1) := by
    have hs : closedBall (f x) r ⊆ closedBall (0:E) 2 := by
      intro y hy
      exact (dist_triangle y (f x) 0).trans (by
        rw [dist_zero_right, hu]
        exact (add_le_add_left ((mem_closedBall.mp hy).trans hr') 1).trans (by norm_num))
    change (∫ y, (closedBall (f x) r).indicator 1 y ∂ρ) = _
    rw [integral_indicator_one measurableSet_closedBall]
    unfold ρ
    rw [measureReal_restrict_apply measurableSet_closedBall, Set.inter_eq_self_of_subset_left hs,
      Measure.addHaar_real_closedBall ν _ hr.le]
  have hb' (y : E) : (∫ x, F (x,y) ∂μ) ≤ m := by
    change (∫ x, ({x | dist y (f x) ≤ r} : Set X).indicator 1 x ∂μ) ≤ m
    rw [integral_indicator_one
      (isClosed_le (continuous_const.dist hf) continuous_const).measurableSet]
    exact hb y
  have hv : 0 < ν.real (ball 0 1) := by
    exact ENNReal.toReal_pos (isOpen_ball.measure_pos ν
      ⟨0, mem_ball_self (by norm_num)⟩).ne' (measure_ball_lt_top.ne)
  apply le_of_mul_le_mul_right _ hv
  calc
    _ = ∫ x, ∫ y, F (x,y) ∂ρ ∂μ := by simp only [he, integral_const, probReal_univ, one_smul]
    _ = ∫ y, ∫ x, F (x,y) ∂μ ∂ρ := by
      rw [← integral_prod F hi, ← integral_prod_swap]
      exact integral_prod _ hi.swap
    _ ≤ ∫ _y, m ∂ρ := integral_mono hi.integral_prod_right (integrable_const _) hb'
    _ = _ := by
      rw [integral_const, smul_eq_mul]
      unfold ρ
      rw [measureReal_restrict_apply_univ, Measure.addHaar_real_closedBall ν _ (by norm_num)]
      ring

private abbrev Mat (g : GaugeGroup) := Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ

private theorem linear_cost (g : GaugeGroup) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ u v : g.image,
      Mirror.w (u⁻¹ * v) ≤ L * dist v.val.val u.val.val := by
  let τ : Mat g →L[ℝ] ℂ := (Matrix.traceLinearMap (Fin (g.n+1)) ℝ ℂ).toContinuousLinearMap
  refine ⟨‖τ‖+1, by simp, ?_⟩
  intro u v
  let M := (u⁻¹ * v).val.val
  have hdist : ‖1 - M‖ ≤ dist v.val.val u.val.val := by
    have hunit : ‖(u⁻¹).val.val‖ = 1 := CStarRing.norm_of_mem_unitary (u⁻¹).val.property
    have hid : (1:Mat g) - M = (u⁻¹).val.val * (u.val.val - v.val.val) := by
      rw [mul_sub]
      change 1 - M = (u⁻¹ * u).val.val - M
      rw [inv_mul_cancel]
      rfl
    rw [hid, dist_comm, dist_eq_norm]
    exact (norm_mul_le _ _).trans (by rw [hunit, one_mul])
  have htr : (τ (1 - M)).re = ((g.n+1 : ℕ) : ℝ) * Mirror.w (u⁻¹ * v) := by
    change (Matrix.trace ((1:Mat g) - M)).re = _
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Complex.sub_re, Complex.natCast_re]
    unfold Mirror.w M
    have hn : ((g.n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  calc
    _ ≤ ((g.n+1 : ℕ) : ℝ) * Mirror.w (u⁻¹ * v) :=
      le_mul_of_one_le_left (Mirror.w_nonneg _) (by simp)
    _ ≤ ‖τ (1 - M)‖ := htr.symm.trans_le (Complex.re_le_norm _)
    _ ≤ ‖τ‖ * ‖1 - M‖ := τ.le_opNorm _
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_right zero_le_one) hdist
      (norm_nonneg _) (by positivity)

/-- Haar probability of small trace cost has a polynomial lower bound,
with the real dimension of the ambient matrix space as exponent. -/
theorem power_ball {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∃ d : ℕ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      c * t^d ≤ μ.real {v | Mirror.w v < t} := by
  obtain ⟨L, hL, hcost⟩ := linear_cost g
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let D := Module.finrank ℝ (Mat g)
  let a := 1 / (4*L)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a^D / 2^D, by positivity, D, ?_⟩
  intro t ht h1
  let r := a*t
  have hr : 0 < r := mul_pos ha ht
  have hr' : r ≤ 1 := by
    exact (mul_le_of_le_one_right ha.le h1).trans
      ((div_le_iff₀ (by positivity : 0 < 4*L)).mpr (by linarith only [hL]))
  let f (u : g.image) : Mat g := u.val.val
  have hf : Continuous f := continuous_id.subtype_val.subtype_val
  have hu (u : g.image) : ‖f u‖ = 1 := CStarRing.norm_of_mem_unitary u.val.property
  let S : Set g.image := {v | Mirror.w v < t}
  rw [div_mul_eq_mul_div, ← mul_pow, div_le_iff₀ (by positivity), mul_comm (μ.real _)]
  let : MeasurableSpace (Mat g) := borel (Mat g)
  let : BorelSpace (Mat g) := ⟨rfl⟩
  apply volume_compare μ f hf hu hr hr'
  intro y
  let A : Set g.image := {x | dist y (f x) ≤ r}
  change μ.real A ≤ μ.real S
  rcases A.eq_empty_or_nonempty with hA|⟨u,hu'⟩
  · simp [hA]
  have hsub : A ⊆ (fun v => u⁻¹ * v) ⁻¹' S := by
    intro v hv
    have hd : dist (f v) (f u) ≤ r+r :=
      (dist_triangle _ y _).trans (add_le_add (by rw [dist_comm]; exact hv) hu')
    change Mirror.w (u⁻¹ * v) < t
    apply lt_of_le_of_lt ((hcost u v).trans (mul_le_mul_of_nonneg_left hd hLp.le))
    have he : L*(r+r) = t/2 := by unfold r a; field_simp; ring
    rw [he]
    exact half_lt_self ht
  apply (measureReal_mono hsub).trans
  simp [measureReal_def]

end Orbit
