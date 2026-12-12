import SliceOrder
import SpaceSlice

/-! # Restricting joint frequency support to a line

The hypothesis tests both frequency variables by compact smooth functions.
Continuity in spatial momentum, proved by dominated convergence, allows the
spatial test to be removed, including on sets of zero three-dimensional volume.
-/

noncomputable section
namespace StressGap
open MeasureTheory Set
open YangMills (Space)
open scoped ContDiff SchwartzMap RealInnerProductSpace

/-- The spatial Fourier transform at an arbitrary real three-momentum. -/
def spatialMomentum (K : ℝ × Space → ℂ) (s : ℝ) (k : Space) : ℂ :=
  ∫ x : Space, K (s, x) * Complex.exp (-Complex.I * (⟪k, x⟫ : ℝ))

private def pairedIntegrand (K : ℝ × Space → ℂ) (μ : ℝ) (f : 𝓢(ℝ, ℝ)) (k : Space) (s : ℝ) :=
  spatialMomentum K s k * Complex.exp (-Complex.I * (μ : ℂ) * s) * angular f s

/-- Pair only in temporal frequency, with centered frequency coordinate x = ω − μ. -/
def temporalTest (K : ℝ × Space → ℂ) (μ : ℝ) (f : 𝓢(ℝ, ℝ)) (k : Space) : ℂ :=
  ∫ s : ℝ, pairedIntegrand K μ f k s

/-- Distributional support on product tests. The two factors have compact
support and their product support is contained in the open frequency gap.
In particular this condition does not evaluate a distribution at a point. -/
def JointSupport (K : ℝ × Space → ℂ) (μ a : ℝ) : Prop :=
  ∀ f : 𝓢(ℝ, ℝ), HasCompactSupport (f : ℝ → ℝ) →
    ∀ g : Space → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    (∀ k ∈ tsupport g, ∀ x ∈ tsupport (f : ℝ → ℝ), a - ‖k‖ < μ + x ∧ μ + x < 3 * μ) →
    (∫ k : Space, g k • temporalTest K μ f k) = 0

variable {K : ℝ × Space → ℂ} {μ a : ℝ}

private lemma norm_phase (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

private lemma momentum_continuous (h : LightCone K) (s : ℝ) :
    Continuous (spatialMomentum K s) := by
  have hK := h.continuous
  apply continuous_of_dominated
    (F := fun k x : Space => K (s, x) * Complex.exp (-Complex.I * (⟪k, x⟫ : ℝ)))
    (bound_integrable := (h.integrable s).norm)
  · intro k
    apply Continuous.aestronglyMeasurable
    fun_prop
  · intro k
    filter_upwards with x
    simp only [norm_mul, norm_phase, mul_one, le_refl]
  · filter_upwards with x
    fun_prop

private lemma momentum_measurable (h : LightCone K) (k : Space) :
    StronglyMeasurable (fun s => spatialMomentum K s k) := by
  have hK := h.continuous
  have ht : Continuous (fun y : ℝ × Space =>
      K y * Complex.exp (-Complex.I * (⟪k, y.2⟫ : ℝ))) := by fun_prop
  exact ht.stronglyMeasurable.integral_prod_right'

private lemma momentum_le (h : LightCone K) (k : Space) (s : ℝ) :
    ‖spatialMomentum K s k‖ ≤ ∫ x : Space, ‖K (s, x)‖ := by
  apply norm_integral_le_of_norm_le (h.integrable s).norm
  filter_upwards with x
  simp only [norm_mul, norm_phase, mul_one, le_refl]

private lemma schwartz_integrable (g : 𝓢(ℝ, ℂ)) (d : ℕ) :
    Integrable (fun s : ℝ => (1 + |s|)^d * ‖g s‖) := by
  suffices ∀ j : ℕ, Integrable (fun s : ℝ => |s|^j * (1 + |s|)^d * ‖g s‖) by
    simpa using this 0
  induction d with
  | zero =>
    intro j
    simpa only [pow_zero, mul_one, Real.norm_eq_abs] using g.integrable_pow_mul volume j
  | succ d ih =>
    intro j
    apply ((ih j).add (ih (j + 1))).congr
    filter_upwards with s
    simp only [Pi.add_apply, pow_succ]
    ring

private lemma paired_bound (h : LightCone K) (μ : ℝ) (f : 𝓢(ℝ, ℝ)) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ k s, ‖pairedIntegrand K μ f k s‖ ≤ b s := by
  obtain ⟨C, d, _, hC⟩ := h.spatial_abs_polynomial
  refine ⟨_, (schwartz_integrable (angular f) d).const_mul C, ?_⟩
  intro k s
  have he : ‖Complex.exp (-Complex.I * (μ : ℂ) * s)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [pairedIntegrand, norm_mul, norm_mul, he, mul_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((momentum_le h k s).trans (hC s)) (norm_nonneg _)

private lemma paired_measurable (h : LightCone K) (μ : ℝ) (f : 𝓢(ℝ, ℝ)) (k : Space) :
    AEStronglyMeasurable (pairedIntegrand K μ f k) volume := by
  have he : Continuous (fun s : ℝ => Complex.exp (-Complex.I * (μ : ℂ) * s)) := by fun_prop
  exact ((momentum_measurable h k).mul he.stronglyMeasurable |>.mul
    (angular f).continuous.stronglyMeasurable).aestronglyMeasurable

theorem temporalTest_continuous (h : LightCone K) (μ : ℝ) (f : 𝓢(ℝ, ℝ)) :
    Continuous (temporalTest K μ f) := by
  obtain ⟨b, hb, hbound⟩ := paired_bound h μ f
  apply continuous_of_dominated (paired_measurable h μ f)
    (fun k => ae_of_all _ (hbound k)) hb
  filter_upwards with s
  exact ((momentum_continuous h s).mul continuous_const).mul continuous_const

private lemma temporalTest_sub (h : LightCone K) (μ : ℝ) (f g : 𝓢(ℝ, ℝ)) (k : Space) :
    temporalTest K μ (f - g) k = temporalTest K μ f k - temporalTest K μ g k := by
  have hint : ∀ u : 𝓢(ℝ, ℝ), Integrable (pairedIntegrand K μ u k) := by
    intro u
    obtain ⟨b, hb, hbound⟩ := paired_bound h μ u
    exact hb.mono' (paired_measurable h μ u k) (ae_of_all _ (hbound k))
  unfold temporalTest
  rw [← integral_sub (hint f) (hint g)]
  apply integral_congr_ae
  filter_upwards with s
  simp [pairedIntegrand, mul_sub]

private lemma temporalTest_axis {f : ℝ → ℝ} (hf : Rapid f) (p : ℝ) :
    temporalTest K μ (asSchwartz hf) (EuclideanSpace.single 0 p) =
      pairing (spatialSlice K) μ p f := by
  have hx (s : ℝ) : spatialMomentum K s (EuclideanSpace.single 0 p) =
      spatialSlice K s (p : ℂ) := by
    unfold spatialMomentum spatialSlice spatialIntegrand
    apply integral_congr_ae
    filter_upwards with x
    simp [EuclideanSpace.inner_single_left, mul_assoc]
  unfold temporalTest pairing pairedIntegrand
  simp_rw [hx, angular_apply]

/-- Convert vanishing on all spatial test functions into pointwise vanishing
on an open region of spatial frequencies after temporal testing. -/
theorem JointSupport.vanishes (hs : JointSupport K μ a) (h : LightCone K)
    {U : Set Space} (hU : IsOpen U) {f : 𝓢(ℝ, ℝ)} (hc : HasCompactSupport (f : ℝ → ℝ))
    (hgap : ∀ k ∈ U, ∀ x ∈ tsupport (f : ℝ → ℝ), a - ‖k‖ < μ + x ∧ μ + x < 3 * μ)
    {k : Space} (hk : k ∈ U) : temporalTest K μ f k = 0 := by
  have ht := temporalTest_continuous h μ f
  have hae : temporalTest K μ f =ᵐ[volume.restrict U] (fun _ => (0 : ℂ)) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (ht.continuousOn.locallyIntegrableOn hU.measurableSet)
    intro g hg hcg hsg
    exact hs f hc g hg hcg (fun q hq => hgap q (hsg hq))
  exact Measure.eqOn_open_of_ae_eq hae hU ht.continuousOn continuousOn_const hk

/-- Near each frequency of interest, the difference of the two rapid
tests is supported inside a compact interval strictly in the joint gap. -/
theorem JointSupport.supported (hs : JointSupport K μ a) (h : LightCone K) :
    Supported (spatialSlice K) μ a := by
  intro p _ f g hf hg hfg
  obtain ⟨δ, hδ, he⟩ := hfg
  let u := asSchwartz hf - asSchwartz hg
  let I := Icc (a - |p| + δ - μ) (3 * μ - δ - μ)
  have hI : tsupport (u : ℝ → ℝ) ⊆ I := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    change f x - g x ≠ 0 at hx
    constructor
    · by_contra! hlt
      exact hx (sub_eq_zero.mpr (he x (.inl (by linarith))))
    · by_contra! hlt
      exact hx (sub_eq_zero.mpr (he x (.inr (by linarith))))
  have hc : HasCompactSupport (u : ℝ → ℝ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hI
  let U := {k : Space | |p| - δ < ‖k‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hk : (EuclideanSpace.single 0 p : Space) ∈ U := by
    change |p| - δ < ‖(EuclideanSpace.single 0 p : Space)‖
    simpa [Real.norm_eq_abs] using sub_lt_self |p| hδ
  have hz : temporalTest K μ u (EuclideanSpace.single 0 p) = 0 := by
    apply hs.vanishes h hU hc _ hk
    intro k hk' x hx
    change |p| - δ < ‖k‖ at hk'
    obtain ⟨hl, hr⟩ := hI hx
    constructor <;> linarith
  unfold u at hz
  rw [temporalTest_sub h, temporalTest_axis, temporalTest_axis, sub_eq_zero] at hz
  exact hz

end StressGap
