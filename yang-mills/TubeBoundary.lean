import Tube

/-! Boundary uniqueness on an upper half-plane and the spectral continuation.
The half-disk proof uses only the maximum modulus principle. -/

noncomputable section
namespace WilsonPair
open YangMills MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace

def upper : Set ℂ := {z | 0 < z.im}

def upperClosed : Set ℂ := {z | 0 ≤ z.im}

lemma upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

lemma upper_closure : closure upper ⊆ upperClosed :=
  closure_minimal (fun z h => show 0 ≤ z.im from le_of_lt h)
    (isClosed_le continuous_const Complex.continuous_im)

private lemma upper_den {w : ℂ} (hw : w ∈ upperClosed) : w + Complex.I ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  rw [Complex.add_im, Complex.I_im, Complex.zero_im] at hi
  change 0 ≤ w.im at hw
  linarith

/-- If a holomorphic function has continuous zero boundary on the real axis,
it vanishes in the upper half-plane. No global growth estimate is needed. -/
theorem upper_zero {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F upper)
    (hc : ContinuousOn F upperClosed) (hb : ∀ t : ℝ, F t = 0)
    {z : ℂ} (hz : z ∈ upper) : F z = 0 := by
  let U := ball (0 : ℂ) (‖z‖+3) ∩ upper
  have hU : Bornology.IsBounded U := isBounded_ball.subset inter_subset_left
  have hzU : z ∈ closure U :=
    subset_closure ⟨by rw [mem_ball, dist_zero_right]; linarith, hz⟩
  have hu : closure U ⊆ upperClosed := (closure_mono inter_subset_right).trans upper_closure
  obtain ⟨B, hB⟩ := hU.isCompact_closure.exists_bound_of_continuousOn (hc.mono hu)
  let g := fun w : ℂ => ((‖z‖+2 : ℝ) : ℂ) / (w + Complex.I)
  have hg : DifferentiableOn ℂ g (closure U) := by
    exact (differentiableOn_const _).div (differentiableOn_id.add_const _)
      (fun w hw => upper_den (hu hw))
  have hg_norm (w : ℂ) : ‖g w‖ = (‖z‖ + 2) / ‖w + Complex.I‖ := by
    unfold g
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hg1 : 1 < ‖g z‖ := by
    rw [hg_norm, one_lt_div (norm_pos_iff.mpr (upper_den (hu hzU)))]
    have := norm_add_le z Complex.I
    rw [Complex.norm_I] at this
    linarith
  by_contra hn
  obtain ⟨n, hn'⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hg1).const_mul_atTop
    (norm_pos_iff.mpr hn)).eventually (eventually_gt_atTop B) |>.exists
  apply hn'.not_ge
  change ‖F z‖ * ‖g z‖^n ≤ B
  rw [← norm_pow, ← norm_mul]
  have hd' : DiffContOnCl ℂ (F * g^n) U :=
    ⟨(hd.mono inter_subset_right).mul ((hg.mono subset_closure).pow n),
      (hc.mono hu).mul (hg.continuousOn.pow n)⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hU hd' ?_ hzU
  intro w hw
  have hw' := frontier_subset_closure hw
  rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow]
  rcases frontier_inter_subset _ _ hw with ha | hr
  · have hw0 := mem_sphere.mp (frontier_ball_subset_sphere ha.1)
    rw [dist_zero_right] at hw0
    have hp : ‖g w‖ ≤ 1 := by
      rw [hg_norm, div_le_one (norm_pos_iff.mpr (upper_den (hu hw')))]
      have hl := norm_sub_le (w + Complex.I) Complex.I
      rw [add_sub_cancel_right, Complex.norm_I] at hl
      linarith
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp)).trans
      (hB w hw')
  · have hr' : 0 = w.im := frontier_lt_subset_eq continuous_const Complex.continuous_im hr.2
    have hreal : (w.re : ℂ) = w := Complex.ext rfl hr'
    rw [← hreal, hb, norm_zero, zero_mul]
    exact (norm_nonneg _).trans (hB w hw')

theorem upper_unique {F G : ℂ → ℂ} (hd : DifferentiableOn ℂ F upper)
    (hc : ContinuousOn F upperClosed) (gd : DifferentiableOn ℂ G upper)
    (gc : ContinuousOn G upperClosed) (hb : ∀ t : ℝ, F t = G t) :
    EqOn F G upper := by
  intro z hz
  exact sub_eq_zero.mp (upper_zero (hd.sub gd) (hc.sub gc)
    (fun t => sub_eq_zero.mpr (hb t)) hz)

/-- A uniform bound above each positive height suffices for differentiating the
integral. Cauchy's estimate bounds the derivative on a smaller disk. -/
theorem upper_integral {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    (J : X → ℂ → ℂ) (hm : ∀ z, AEStronglyMeasurable (fun x => J x z) ν)
    (hd : ∀ x, DifferentiableOn ℂ (J x) upper)
    (hb : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ᵐ x ∂ν, ∀ z : ℂ, r ≤ z.im → ‖J x z‖ ≤ C) :
    DifferentiableOn ℂ (fun z => ∫ x, J x z ∂ν) upper := by
  intro p hp
  let r := p.im / 3
  have hr : 0 < r := div_pos hp (by norm_num)
  have hrp : 3*r = p.im := by unfold r; ring
  obtain ⟨C, hC⟩ := hb r hr
  have hnear {z : ℂ} (hz : dist z p ≤ 2*r) : r ≤ z.im := by
    have h := (le_abs_self _).trans (Complex.abs_im_le_norm (p-z))
    rw [Complex.sub_im, ← dist_eq_norm, dist_comm] at h
    linarith
  have hball : ball p r ⊆ upper := by
    intro z hz
    exact hr.trans_le (hnear (by linarith [mem_ball.mp hz]))
  have hint : Integrable (fun x => J x p) ν :=
    (integrable_const C).mono' (hm p) (hC.mono fun _ hx => hx p (by linarith))
  have hmeas : AEStronglyMeasurable (fun x => deriv (J x) p) ν := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] p)
      (f := fun z x => slope (J x) p z) (fun z => ?_) ?_
    · simp only [slope_def_field, div_eq_mul_inv]
      exact ((hm z).sub (hm p)).mul (aestronglyMeasurable_const (b := (z - p)⁻¹))
    · exact ae_of_all _ fun x => hasDerivAt_iff_tendsto_slope.mp
        ((hd x).differentiableAt (upper_open.mem_nhds hp)).hasDerivAt
  have hbound : ∀ᵐ x ∂ν, ∀ z ∈ ball p r, ‖deriv (J x) z‖ ≤ C / r := by
    filter_upwards [hC] with x hx
    intro z hz
    have hsmall {w : ℂ} (hw : w ∈ closedBall z r) : r ≤ w.im :=
      hnear ((dist_triangle w z p).trans (by linarith [mem_closedBall.mp hw, mem_ball.mp hz]))
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      ((hd x).diffContOnCl_ball fun w hw => hr.trans_le (hsmall hw))
      (fun w hw => hx w (hsmall (sphere_subset_closedBall hw)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => J x z) (F' := fun z x => deriv (J x) z)
    (ball_mem_nhds p hr) (Eventually.of_forall hm) hint hmeas
    hbound (integrable_const (C/r)) (ae_of_all _ fun x z hz =>
      ((hd x).differentiableAt (upper_open.mem_nhds (hball hz))).hasDerivAt)
      ).2.differentiableAt.differentiableWithinAt

private def oscillation (p : Spacetime) (z : ℂ) : ℂ :=
  Complex.exp (z * (time p : ℂ) * Complex.I)

def spectralTube (ν : Measure Spacetime) (z : ℂ) : ℂ :=
  ∫ p, oscillation p z ∂ν

private lemma oscillation_measurable (ν : Measure Spacetime) (z : ℂ) :
    AEStronglyMeasurable (fun p => oscillation p z) ν := by
  have ht : Continuous time := PiLp.continuous_apply 2 _ timeAxis
  apply Continuous.aestronglyMeasurable
  unfold oscillation
  fun_prop

private lemma oscillation_bound {p : Spacetime} (hp : 0 ≤ time p) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖oscillation p z‖ ≤ 1 := by
  rw [oscillation, Complex.norm_exp, Real.exp_le_one_iff]
  simpa [Complex.mul_re, Complex.mul_im] using mul_nonneg hz hp

lemma spectralTube_cont {ν : Measure Spacetime} [IsFiniteMeasure ν]
    (hp : ∀ᵐ p ∂ν, 0 ≤ time p) : ContinuousOn (spectralTube ν) upperClosed := by
  refine continuousOn_of_dominated (μ := ν) (F := fun z p => oscillation p z)
    (fun z _ => oscillation_measurable ν z) ?_ (integrable_const (1 : ℝ)) ?_
  · intro z hz
    exact hp.mono fun _ h => oscillation_bound h hz
  · refine ae_of_all _ fun _ => ?_
    unfold oscillation
    fun_prop

lemma spectralTube_diff {ν : Measure Spacetime} [IsFiniteMeasure ν]
    (hp : ∀ᵐ p ∂ν, 0 ≤ time p) : DifferentiableOn ℂ (spectralTube ν) upper := by
  refine upper_integral (ν := ν) oscillation (oscillation_measurable ν) ?_ ?_
  · intro p
    unfold oscillation
    fun_prop
  · intro r hr
    exact ⟨1, hp.mono fun _ h _ hz => oscillation_bound h (hr.le.trans hz)⟩

lemma spectralTube_boundary {H : HilbertSpace} {L : FieldLabels} {A : WightmanTheory H L}
    (ha : A.W0) (v : H.carrier) (t : ℝ) :
    spectralTube (A.energyMomentum.diagonal v) (t : ℂ) =
      inner ℂ v (A.translations.operator (EuclideanSpace.single timeAxis t) v) := by
  rw [← ha.spectralRepresentation, charFun_apply, spectralTube]
  apply integral_congr_ae
  filter_upwards with p
  simp [EuclideanSpace.inner_single_right, oscillation, time]

def imaginarySample (j : ℕ) : ℂ := ((j+1 : ℕ) : ℂ) * Complex.I

lemma imaginarySample_mem (j : ℕ) : imaginarySample j ∈ upper := by
  simp [upper, imaginarySample]
  positivity

lemma spectralTube_imaginary (ν : Measure Spacetime) (j : ℕ) :
    spectralTube ν (imaginarySample j) = (laplacePair ν j : ℂ) := by
  rw [laplacePair, spectralTube, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with p
  rw [oscillation, imaginarySample, ← Real.exp_nat_mul, Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast]
  congr 1
  rw [mul_right_comm _ Complex.I, mul_assoc, Complex.I_mul_I]
  ring

/-- Continuous upper-half-plane continuation identifies the positive imaginary
time values with the diagonal Laplace transform, directly from W0. -/
theorem laplace_of_boundary {H : HilbertSpace} {L : FieldLabels} {A : WightmanTheory H L}
    (ha : A.W0) (v : H.carrier) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F upper)
    (hc : ContinuousOn F upperClosed)
    (hb : ∀ t : ℝ, F t = inner ℂ v (A.translations.operator (EuclideanSpace.single timeAxis t) v))
    (j : ℕ) :
    laplacePair (A.energyMomentum.diagonal v) j = (F (imaginarySample j)).re := by
  have hp := diagonal_nonnegative_energy ha v
  have hu := upper_unique (spectralTube_diff hp) (spectralTube_cont hp) hd hc
    (fun t => (spectralTube_boundary ha v t).trans (hb t).symm)
  rw [← hu (imaginarySample_mem j), spectralTube_imaginary, Complex.ofReal_re]

/-- The continuation need only be given on the open upper half-plane. -/
theorem laplace_of_tendsto {H : HilbertSpace} {L : FieldLabels} {A : WightmanTheory H L}
    (ha : A.W0) (v : H.carrier) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F upper)
    (hb : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ))
      (𝓝 (inner ℂ v (A.translations.operator (EuclideanSpace.single timeAxis t) v))))
    (j : ℕ) :
    laplacePair (A.energyMomentum.diagonal v) j = (F (imaginarySample j)).re := by
  classical
  let G := spectralTube (A.energyMomentum.diagonal v)
  let F' := upper.piecewise F G
  have hg : ContinuousOn G upperClosed := spectralTube_cont (diagonal_nonnegative_energy ha v)
  have hp (z : ℂ) (hz : z ∈ upper) : F' z = F z := piecewise_eq_of_mem upper F G hz
  have hn (z : ℂ) (hz : z ∈ frontier upper) : upper.piecewise F G z = G z := by
    have him : 0 = z.im := frontier_lt_subset_eq continuous_const Complex.continuous_im hz
    exact piecewise_eq_of_notMem upper F G (show ¬ 0 < z.im by linarith)
  have hc : ContinuousOn F' upperClosed := by
    refine ContinuousOn.piecewise' ?_ ?_ (hd.continuousOn.mono inter_subset_right)
      (hg.mono inter_subset_left)
    · intro z hz
      rw [hn z hz.2]
      have him : 0 = z.im := frontier_lt_subset_eq continuous_const Complex.continuous_im hz.2
      have hreal : (z.re : ℂ) = z := Complex.ext rfl him
      rw [← hreal, show G z.re = _ from spectralTube_boundary ha v z.re]
      exact (hb z.re).mono_left (nhdsWithin_mono _ inter_subset_right)
    · intro z hz
      rw [hn z hz.2]
      exact (hg z hz.1).mono inter_subset_left
  rw [← hp _ (imaginarySample_mem j)]
  refine laplace_of_boundary ha v (hd.congr hp) hc ?_ j
  intro t
  have ht : (t : ℂ) ∉ upper := by simp [upper]
  exact (piecewise_eq_of_notMem upper F G ht).trans (spectralTube_boundary ha v t)

end WilsonPair
