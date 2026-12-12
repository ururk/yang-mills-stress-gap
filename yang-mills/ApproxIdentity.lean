import Mathlib
import YangMills.Wightman

/-! # Normalized compact test functions and diagonal pair measures -/

noncomputable section
namespace WilsonPair
open YangMills MeasureTheory Filter Set Metric
open scoped Topology ContDiff

section Bumps

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

private def smallBump (k : ℕ) : ContDiffBump (0 : V) :=
  ⟨(1 / ((k : ℝ) + 1)) / 2, 1 / ((k : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩

def unitBump (k : ℕ) : SchwartzMap V ℂ :=
  let u := smallBump V k
  SchwartzMap.postcompCLM Complex.ofRealCLM
    ((u.hasCompactSupport_normed (μ := volume)).toSchwartzMap (u.contDiff_normed (n := ⊤)))

lemma unitBump_real (k : ℕ) (x : V) : ((unitBump V k x).re : ℂ) = unitBump V k x := rfl

lemma unitBump_nonneg (k : ℕ) (x : V) : 0 ≤ (unitBump V k x).re :=
  (smallBump V k).nonneg_normed (μ := volume) x

lemma unitBump_integral (k : ℕ) : (∫ x, unitBump V k x) = 1 := by
  change (∫ x, (((smallBump V k).normed volume x : ℝ) : ℂ)) = 1
  rw [integral_complex_ofReal, ContDiffBump.integral_normed, Complex.ofReal_one]

lemma unitBump_bound (k : ℕ) {x : V} (hx : unitBump V k x ≠ 0) : ‖x‖ < 1 / ((k : ℝ) + 1) := by
  have hx' : x ∈ Function.support ((smallBump V k).normed volume) := by
    change (((smallBump V k).normed volume x : ℝ) : ℂ) ≠ 0 at hx
    exact fun he => hx (by rw [he, Complex.ofReal_zero])
  rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at hx'
  exact hx'

lemma unitBump_compact (k : ℕ) : HasCompactSupport ⇑(unitBump V k) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : V) (1 / ((k : ℝ) + 1)))
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact (unitBump_bound V k hx).le

end Bumps

def testDensity (f : YangMills.TestFunction) : Measure Spacetime :=
  volume.withDensity (fun x => ENNReal.ofReal (f x).re)

private lemma normalized_density {E : Type*} [MeasureSpace E] (u : E → ℝ)
    (hn : ∀ x, 0 ≤ u x) (hi : (∫ x, u x) = 1) :
    IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (u x)) := by
  have hu := Integrable.of_integral_ne_zero (hi.trans_ne one_ne_zero)
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ hn), hi, ENNReal.ofReal_one]

theorem density_prob (f : YangMills.TestFunction) (hn : ∀ x, 0 ≤ (f x).re)
    (hi : (∫ x, f x) = 1) : IsProbabilityMeasure (testDensity f) := by
  apply normalized_density _ hn
  exact (integral_re f.integrable).trans (by rw [hi]; rfl)

theorem density_integral (f : YangMills.TestFunction) (hn : ∀ x, 0 ≤ (f x).re)
    (hr : ∀ x, ((f x).re : ℂ) = f x) (F : Spacetime → ℂ) :
    (∫ x, F x ∂testDensity f) = ∫ x, f x * F x := by
  unfold testDensity
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hn x), ← Complex.coe_smul, hr, smul_eq_mul]

theorem density_support (f : YangMills.TestFunction) :
    ∀ᵐ y ∂testDensity f, y ∈ tsupport f := by
  unfold testDensity
  rw [ae_withDensity_iff (by fun_prop)]
  filter_upwards with x hx
  apply subset_tsupport
  intro he
  exact hx (by simp [he])

def b (k : ℕ) : YangMills.TestFunction := unitBump Spacetime k

theorem b_real (k : ℕ) (x : Spacetime) : ((b k x).re : ℂ) = b k x := unitBump_real _ _ _
theorem b_nonneg (k : ℕ) (x : Spacetime) : 0 ≤ (b k x).re := unitBump_nonneg _ _ _
theorem b_integral (k : ℕ) : (∫ x, b k x) = 1 := unitBump_integral _ _
theorem b_compact (k : ℕ) : HasCompactSupport ⇑(b k) := unitBump_compact _ _

def sigma (k : ℕ) := testDensity (b k)

instance sigma_prob (k : ℕ) : IsProbabilityMeasure (sigma k) :=
  density_prob (b k) (b_nonneg k) (b_integral k)

theorem sigma_integral (k : ℕ) (F : Spacetime → ℂ) :
    (∫ x, F x ∂sigma k) = ∫ x, b k x * F x :=
  density_integral (b k) (b_nonneg k) (b_real k) F

theorem sigma_shrink (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ᵐ x ∂sigma k, ‖x‖ < δ := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with k hk
  unfold sigma testDensity
  rw [ae_withDensity_iff (by fun_prop)]
  filter_upwards with x hx
  exact (unitBump_bound Spacetime k (x := x)
    (show b k x ≠ 0 from fun he => hx (by simp [he]))).trans hk

/-- The two-point Euclidean norm is the Hilbert product norm. -/
private def splitPair : Points 2 ≃ₗᵢ[ℝ] WithLp 2 (Spacetime × Spacetime) where
  toFun x := WithLp.toLp 2 (x 0, x 1)
  invFun p := WithLp.toLp 2 ![p.fst, p.snd]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2 _ x, Fin.sum_univ_two]
    rfl

def rho (k : ℕ) : Measure (Points 2) :=
  volume.withDensity (fun x => ENNReal.ofReal ((b k (x 0)).re * (b k (x 1)).re))

theorem rho_def (k : ℕ) : rho k = volume.withDensity (fun x : Points 2 =>
    ENNReal.ofReal ((b k (x 0)).re * (b k (x 1)).re)) := rfl

instance rho_prob (k : ℕ) : IsProbabilityMeasure (rho k) := by
  apply normalized_density _ (fun x => mul_nonneg (b_nonneg _ _) (b_nonneg _ _))
  let u (x : Spacetime) := (b k x).re
  have hu : (∫ x, u x) = 1 := by
    unfold u
    exact (integral_re (b k).integrable).trans (by rw [b_integral]; rfl)
  calc
    _ = ∫ x : WithLp 2 (Spacetime × Spacetime), u x.fst * u x.snd :=
      splitPair.measurePreserving.integral_comp splitPair.toHomeomorph.measurableEmbedding
        (fun x => u x.fst * u x.snd)
    _ = ∫ x : Spacetime × Spacetime, u x.1 * u x.2 :=
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Spacetime Spacetime).integral_comp'
        (fun x => u x.1 * u x.2)
    _ = 1 := by rw [Measure.volume_eq_prod, integral_prod_mul, hu, one_mul]

theorem rho_shrink (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ᵐ x ∂rho k, ‖x‖ < δ := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (half_pos hδ))] with k hk
  unfold rho
  rw [ae_withDensity_iff (by fun_prop)]
  filter_upwards with x hx
  have hx₀ := (unitBump_bound Spacetime k
    (show b k (x 0) ≠ 0 from fun he => hx (by simp [he]))).trans hk
  have hx₁ := (unitBump_bound Spacetime k
    (show b k (x 1) ≠ 0 from fun he => hx (by simp [he]))).trans hk
  have he := PiLp.norm_sq_eq_of_L2 _ x
  rw [Fin.sum_univ_two] at he
  nlinarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg x]

end WilsonPair
