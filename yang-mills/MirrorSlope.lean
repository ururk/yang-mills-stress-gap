import MirrorDeriv

/-! The covariance of opposite strip costs is bounded by a quarter of
the curvature of the diagonal log partition function. Its integral is
therefore bounded by a secant slope beyond the integration interval. -/

noncomputable section
namespace Mirror
open MeasureTheory Seam

private theorem slope_bound {f m v q : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (m s) s) (hm : ∀ s, HasDerivAt m (v s) s)
    (hn : ∀ s, 0 ≤ m s) (hq : Continuous q) (hp : ∀ s, 0 ≤ q s)
    (hv : ∀ s, 4 * q s ≤ v s) {b c : ℝ} (hb : 0 ≤ b) (hc : b < c) :
    (∫ s in (0:ℝ)..b, q s) ≤ (f c - f 0) / (4*(c-b)) := by
  let I (x : ℝ) := ∫ s in (0:ℝ)..x, q s
  have hI (x : ℝ) : HasDerivAt I (q x) x :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have hmono : Monotone (fun x => m x - 4 * I x) :=
    monotone_of_hasDerivAt_nonneg (fun x => (hm x).sub ((hI x).const_mul 4))
      (fun x => sub_nonneg.mpr (hv x))
  have hzero : I 0 = 0 := by simp [I]
  have him := hmono hb
  simp only [hzero] at him
  have hmm := monotone_of_hasDerivAt_nonneg hm (fun x =>
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hp x)).trans (hv x))
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f m hc hfc.continuousOn (fun x _ => hf x)
  have hmb : 4 * I b ≤ m t := by linarith only [him, hn 0, hmm ht.1.le]
  have hf0 := monotone_of_hasDerivAt_nonneg hf hn hb
  have hh := (le_div_iff₀ (sub_pos.mpr hc)).mp (hmb.trans_eq he)
  change I b ≤ _
  rw [le_div_iff₀ (by linarith)]
  linarith only [hh,hf0]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {W A : X → ℝ} {θ : X → X} {r : X → X → Prop}

private def expectation (μ : Measure X) [IsProbabilityMeasure μ] (P : C(X,ℝ)) :
    C(X,ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∫ x, P x * f x ∂μ) / ∫ x, P x ∂μ
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add]
    rw [integral_add (f := fun x => P x * f x) (g := fun x => P x * g x)
      ((P.continuous.mul f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((P.continuous.mul g.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)), add_div]
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_left_comm (P _) c, integral_const_mul, mul_div_assoc]

omit [CompactSpace X] [BorelSpace X] [MeasurableSpace X] in
private theorem variance_bound (L : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hn : L 1 = 1) (hp : ∀ f, 0 ≤ L (f*f)) (F G : C(X,ℝ)) :
    4 * (L (F*G) - L F * L G) ≤ L ((F+G)*(F+G)) - L (F+G) * L (F+G) := by
  have h := hp (F-G - (L F-L G) • (1 : C(X,ℝ)))
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    map_sub, map_smul, smul_eq_mul, hn, mul_comm G F] at h
  simp only [add_mul, mul_add, map_add, mul_comm G F]
  linarith only [h]

private theorem log_derivatives (hp : RP μ W θ r) (hw : Continuous W) (hw' : ∀ x, 0 < W x)
    (ha : Continuous A) (s : ℝ) :
    let B := A ∘ θ
    let m := fun t => tiltMean μ W A B t t (A+B)
    HasDerivAt (fun t => Real.log (tilt μ W A B t t)) (m s) s ∧
      HasDerivAt m (cov μ W A B s s (A+B) (A+B)) s := by
  have hz := (tilt_pos μ hw hw' ha (ha.comp hp.cont) s s).ne'
  have h₁ := moment_deriv μ hw (ha.add (ha.comp hp.cont))
    (continuous_const : Continuous (fun _ : X => (0:ℝ)))
    (continuous_const : Continuous (fun _ : X => (1:ℝ))) s
  have h₂ := moment_deriv μ hw (ha.add (ha.comp hp.cont))
    (continuous_const : Continuous (fun _ : X => (0:ℝ))) (ha.add (ha.comp hp.cont)) s
  have he (t : ℝ) (x : X) : Real.exp (t * (A x + (A ∘ θ) x)) =
      Real.exp (t * A x + t * (A ∘ θ) x) := by rw [mul_add]
  simp only [Pi.add_apply, add_zero, mul_one, one_mul, he] at h₁ h₂
  dsimp only
  refine ⟨h₁.log hz, ?_⟩
  convert! h₂.div h₁ hz using 1
  unfold cov tiltMean
  simp only [Pi.add_apply, Pi.mul_apply]
  unfold tilt at *
  field_simp

theorem integral_mixed (hp : RP μ W θ r) (hw : Continuous W) (hw' : ∀ x, 0 < W x)
    (ha : Continuous A) (hl : Local r A) (hn : ∀ x, 0 ≤ A x)
    {b c : ℝ} (hb : 0 ≤ b) (hc : b < c) :
    (∫ s in (0:ℝ)..b, mixed μ W A (A ∘ θ) s s) ≤
      (Real.log (tilt μ W A (A ∘ θ) c c) - Real.log (tilt μ W A (A ∘ θ) 0 0)) /
        (4*(c-b)) := by
  let B := A ∘ θ
  let m (s : ℝ) := tiltMean μ W A B s s (A+B)
  let v (s : ℝ) := cov μ W A B s s (A+B) (A+B)
  refine slope_bound (f := fun t => Real.log (tilt μ W A B t t)) (m := m) (v := v)
    (fun s => (log_derivatives hp hw hw' ha s).1)
    (fun s => (log_derivatives hp hw hw' ha s).2) ?_
    (cov_cont hp hw hw' ha ha (ha.comp hp.cont)) ?_ ?_ hb hc
  · intro s
    exact div_nonneg (integral_nonneg fun x => mul_nonneg
      (mul_pos (hw' x) (Real.exp_pos _)).le (add_nonneg (hn x) (hn (θ x))))
      (tilt_pos μ hw hw' ha (ha.comp hp.cont) s s).le
  · intro s
    change 0 ≤ mixed μ W A (A ∘ θ) s s
    rw [← centered_norm hp hw hw' ha s]
    apply hp.pos
    · unfold centered unitVec
      fun_prop
    intro x y he
    simp only [centered, unitVec, hl x y he]
  · intro s
    let F : C(X,ℝ) := ⟨A,ha⟩
    let G : C(X,ℝ) := ⟨B,ha.comp hp.cont⟩
    let P : C(X,ℝ) := ⟨fun x => W x * Real.exp (s * A x + s * B x),
      hw.mul ((continuous_const.mul ha).add (continuous_const.mul (ha.comp hp.cont))).rexp⟩
    have hz : 0 < ∫ x, P x ∂μ := tilt_pos μ hw hw' ha (ha.comp hp.cont) s s
    have h₁ : expectation μ P 1 = 1 := by
      change (∫ x, P x * 1 ∂μ) / (∫ x, P x ∂μ) = 1
      simp only [mul_one, div_self hz.ne']
    have h₂ (f : C(X,ℝ)) : 0 ≤ expectation μ P (f*f) :=
      div_nonneg (integral_nonneg fun x => mul_nonneg (mul_pos (hw' x) (Real.exp_pos _)).le
        (mul_self_nonneg (f x))) hz.le
    exact variance_bound _ h₁ h₂ F G

end Mirror
