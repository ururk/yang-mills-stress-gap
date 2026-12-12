import StressCriterion

/-! Positive time samples and smearing in §2 of StressGap.md.
The zeroth moment is the sample at time one. Its convergence bounds the masses
of the measures after weighting by one factor of exp(-E). -/

noncomputable section
namespace WilsonPair
open MeasureTheory Filter Set YangMills
open scoped Topology NNReal ENNReal InnerProductSpace

/-- The time j+1 Laplace integral of a vacuum spectral measure. -/
def laplacePair (μ : Measure Spacetime) (j : ℕ) :=
  ∫ p, Real.exp (-time p)^(j+1) ∂μ

/-- Only diagonal approximating pairs are needed. The unweighted total masses
need not remain bounded as the smearing regions shrink. -/
structure LaplaceLimit (μ : ℕ → Measure Spacetime) (a : ℕ → ℂ) : Prop where
  finite : ∀ k, IsFiniteMeasure (μ k)
  positive : ∀ k, ∀ᵐ p ∂μ k, 0 ≤ time p
  limit : ∀ j : ℕ, Tendsto (fun k => laplacePair (μ k) j) atTop (𝓝 (a j).re)

namespace LaplaceLimit
variable {μ : ℕ → Measure Spacetime} {a : ℕ → ℂ}

private def decay (p : Spacetime) : Interval :=
  ⟨Real.exp (-max (time p) 0), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

private lemma decay_cont : Continuous decay := by
  have ht : Continuous time := PiLp.continuous_apply 2 _ timeAxis
  unfold decay
  fun_prop

private lemma weight_integrable (ν : Measure Spacetime) [IsFiniteMeasure ν] :
    Integrable (fun p => (decay p : ℝ)) ν := by
  apply (integrable_const (1 : ℝ)).mono'
    (continuous_subtype_val.comp decay_cont).aestronglyMeasurable
  filter_upwards with p
  change ‖(decay p : ℝ)‖ ≤ 1
  rw [Real.norm_of_nonneg (decay p).property.1]
  exact (decay p).property.2

private def tilted (ν : Measure Spacetime) [IsFiniteMeasure ν] : FiniteMeasure Interval :=
  ⟨(ν.withDensity (fun p => ENNReal.ofReal (decay p : ℝ))).map decay, by
    have := isFiniteMeasure_withDensity_ofReal (weight_integrable ν).2
    infer_instance⟩

private def momentsOf (σ : FiniteMeasure Interval) (j : ℕ) : ℝ :=
  ∫ x, (x : ℝ)^j ∂(σ : Measure Interval)

private lemma momentsOf_tilted (ν : Measure Spacetime) [IsFiniteMeasure ν]
    (hp : ∀ᵐ p ∂ν, 0 ≤ time p) (j : ℕ) :
    momentsOf (tilted ν) j = laplacePair ν j := by
  change (∫ x : Interval, (x : ℝ)^j ∂(ν.withDensity
    (fun p => ENNReal.ofReal (decay p : ℝ))).map decay) = _
  rw [integral_map (f := fun x : Interval => (x : ℝ)^j) decay_cont.aemeasurable
      (continuous_subtype_val.pow j).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (f := fun p => ENNReal.ofReal (decay p : ℝ))
      (continuous_subtype_val.comp decay_cont).measurable.ennreal_ofReal
      (ae_of_all _ (fun p => ENNReal.ofReal_lt_top)), laplacePair]
  apply integral_congr_ae
  filter_upwards [hp] with p h
  rw [ENNReal.toReal_ofReal (decay p).property.1, smul_eq_mul, pow_succ']
  simp [decay, max_eq_left h]

private lemma momentsOf_cont : Continuous momentsOf := by
  apply continuous_pi
  intro j
  exact FiniteMeasure.continuous_integral_continuousMap
    (⟨fun x : Interval => (x : ℝ)^j, continuous_subtype_val.pow j⟩ : C(Interval, ℝ))

private lemma momentsOf_zero (σ : FiniteMeasure Interval) :
    momentsOf σ 0 = (σ.mass : ℝ) := by
  simp only [momentsOf, pow_zero, integral_const, smul_eq_mul, mul_one]
  rw [Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

/-- Compactness is used on the image of the bounded-mass set in the product
of copies of ℝ. This passes all moments to the limit simultaneously. -/
theorem represent (h : LaplaceLimit μ a) :
    ∃ σ : Measure Interval, IsFiniteMeasure σ ∧ ∀ j : ℕ,
      (a j).re = ∫ x, (x : ℝ)^j ∂σ := by
  let := h.finite
  let ν := fun k => tilted (μ k)
  let B : ℝ≥0 := ⟨|(a 0).re| + 1, by positivity⟩
  have hlim (j : ℕ) : Tendsto (fun k => momentsOf (ν k) j) atTop (𝓝 (a j).re) := by
    simp_rw [ν, fun k => momentsOf_tilted (μ k) (h.positive k)]
    exact h.limit j
  have hm : ∀ᶠ k in atTop, (ν k).mass ≤ B := by
    have hb : (a 0).re < (B : ℝ) := (le_abs_self _).trans_lt (lt_add_one _)
    filter_upwards [(hlim 0).eventually (gt_mem_nhds hb)] with k hk
    rw [momentsOf_zero] at hk
    exact NNReal.coe_le_coe.mp hk.le
  have hc := ((isCompact_setOfPred_finiteMeasure_le_of_compactSpace Interval B).image
    momentsOf_cont).isClosed
  obtain ⟨σ, _, hσ⟩ := hc.mem_of_tendsto
    (show Tendsto (fun k => momentsOf (ν k)) atTop (𝓝 (fun j => (a j).re)) from
      tendsto_pi_nhds.mpr hlim)
    (hm.mono (fun k hk => ⟨ν k, hk, rfl⟩))
  exact ⟨σ, inferInstance, fun j => (congrFun hσ j).symm⟩

def weight (j : ℕ) (p : Spacetime) : ℝ :=
  Real.exp (-time p)^(j+1) * (1 - Real.exp (-time p))^2

private lemma weight_cont (j : ℕ) : Continuous (weight j) := by
  have ht : Continuous time := PiLp.continuous_apply 2 _ timeAxis
  unfold weight
  fun_prop

private lemma weight_nn (j : ℕ) : 0 ≤ weight j :=
  fun _ => mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (sq_nonneg _)

lemma weight_int {ν : Measure Spacetime} [IsFiniteMeasure ν]
    (hp : ∀ᵐ p ∂ν, 0 ≤ time p) (j : ℕ) : Integrable (weight j) ν := by
  apply (integrable_const (1 : ℝ)).mono' (weight_cont j).aestronglyMeasurable
  filter_upwards [hp] with p ht
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  rw [Real.norm_of_nonneg (weight_nn j p)]
  exact mul_le_one₀ (pow_le_one₀ (Real.exp_pos _).le he) (sq_nonneg _)
    (pow_le_one₀ (sub_nonneg.mpr he) (sub_le_self _ (Real.exp_pos _).le))

lemma weight_pair {ν : Measure Spacetime} [IsFiniteMeasure ν]
    (hp : ∀ᵐ p ∂ν, 0 ≤ time p) (j : ℕ) :
    (∫ p, weight j p ∂ν) = (laplacePair ν j - laplacePair ν (j+1)) -
      (laplacePair ν (j+1) - laplacePair ν (j+2)) := by
  have ht : Continuous time := PiLp.continuous_apply 2 _ timeAxis
  have hi (k : ℕ) : Integrable (fun p => Real.exp (-time p)^(k+1)) ν := by
    apply (integrable_const (1 : ℝ)).mono'
      (show Continuous (fun p => Real.exp (-time p)^(k+1)) by fun_prop).aestronglyMeasurable
    filter_upwards [hp] with p h
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h))
  unfold laplacePair
  rw [← integral_sub' (hi j) (hi (j+1)), ← integral_sub' (hi (j+1)) (hi (j+2)),
    ← integral_sub ((hi j).sub (hi (j+1))) ((hi (j+1)).sub (hi (j+2)))]
  apply integral_congr_ae
  filter_upwards with p
  simp only [weight, pow_succ, Pi.sub_apply]
  ring

/-- A lower bound on the approximating measures of open sets suffices.
The approximants may have unbounded total mass. -/
theorem dominated_of_open (h : LaplaceLimit μ a) (ν : Measure Spacetime) [IsFiniteMeasure ν]
    (ho : ∀ G, IsOpen G → ν G ≤ liminf (fun k => μ k G) atTop) :
    Dominated ν (fun j => (diff a j).re) := by
  let := h.finite
  intro j
  have ht : Tendsto (fun k => ∫ p, weight j p ∂μ k) atTop (𝓝 (diff a j).re) := by
    simp_rw [fun k => weight_pair (h.positive k) j, diff, Complex.sub_re]
    exact ((h.limit j).sub (h.limit (j+1))).sub ((h.limit (j+1)).sub (h.limit (j+2)))
  have hn : 0 ≤ (diff a j).re := ge_of_tendsto ht
    (Eventually.of_forall fun _ => integral_nonneg (weight_nn j))
  have he := ENNReal.tendsto_ofReal ht
  have hi (k : ℕ) := ofReal_integral_eq_lintegral_ofReal
    (weight_int (h.positive k) j) (ae_of_all _ (weight_nn j))
  simp_rw [hi] at he
  have hfatou := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (weight_cont j) (weight_nn j) ho
  rw [he.liminf_eq] at hfatou
  have hpos : ∀ᵐ p : Spacetime ∂ν.restrict Spectral.positive, 0 ≤ time p := by
    filter_upwards [ae_restrict_mem Spectral.positive_meas] with p hp
    exact (show 0 < time p from hp).le
  have hid (p : Spacetime) : Real.exp (-((j+1 : ℕ) : ℝ) * time p) *
      (1 - Real.exp (-time p)) ^ 2 = weight j p := by
    rw [weight, ← Real.exp_nat_mul, mul_neg, neg_mul]
  simp_rw [hid]
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  rw [ofReal_integral_eq_lintegral_ofReal (weight_int hpos j) (ae_of_all _ (weight_nn j))]
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans hfatou

end LaplaceLimit

section Smearing
variable {H : HilbertSpace} {L : FieldLabels} {A : WightmanTheory H L}

theorem diagonal_nonnegative_energy (ha : A.W0) (v : H.carrier) :
    ∀ᵐ p ∂A.energyMomentum.diagonal v, 0 ≤ time p := by
  have hcone : MeasurableSet forwardCone := by
    have hs : Continuous spatial := (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
      (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)
    exact measurableSet_le hs.norm.measurable
      (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis).measurable
  have he := A.energyMomentum.diagonalIdentity hcone.compl v
  rw [ha.positiveEnergy, zero_apply, inner_zero_right, Complex.ofReal_eq_zero,
    measureReal_eq_zero_iff] at he
  have h : ∀ᵐ p ∂A.energyMomentum.diagonal v, p ∈ forwardCone := ae_iff.mpr he
  exact h.mono fun p hp => (norm_nonneg (spatial p)).trans hp

/-- The spectral measure of a translated vector agrees on every Borel set
with the original one. This follows directly from the W0 characteristic function. -/
theorem translated_diagonal (ha : A.W0) (v : H.carrier) (x : Spacetime) :
    A.energyMomentum.diagonal (A.translations.operator x v) = A.energyMomentum.diagonal v := by
  apply Measure.ext_of_charFun
  funext y
  have he : A.translations.operator y (A.translations.operator x v) =
      A.translations.operator x (A.translations.operator y v) := by
    rw [← ContinuousLinearMap.comp_apply, A.translations.add, add_comm,
      ← A.translations.add, ContinuousLinearMap.comp_apply]
  rw [ha.spectralRepresentation, ha.spectralRepresentation, he]
  exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (A.translations.operator x)).mp
    (A.translations.unitary x) _ _

theorem projection_mass (E : EnergyMomentumMeasure H) {G : Set Spacetime}
    (hG : MeasurableSet G) (v : H.carrier) :
    (E.diagonal v).real G = ‖E.projection G v‖^2 := by
  have hi := ContinuousLinearMap.adjoint_inner_left (E.projection G) (E.projection G v) v
  have he := DFunLike.congr_fun (E.intersection hG hG) v
  rw [inter_self, ContinuousLinearMap.comp_apply] at he
  rw [E.selfAdjoint hG, he, ← E.diagonalIdentity hG, inner_self_eq_norm_sq_to_K] at hi
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact hi.symm

def averaged (A : WightmanTheory H L) (ρ : Measure Spacetime) (v : H.carrier) : H.carrier :=
  ∫ x, A.translations.operator x v ∂ρ

/-- A probability average of translations contracts every spectral projection. -/
theorem averaged_projection (ha : A.W0) (ρ : Measure Spacetime) [IsProbabilityMeasure ρ]
    {G : Set Spacetime} (hG : MeasurableSet G) (v : H.carrier) :
    ‖A.energyMomentum.projection G (averaged A ρ v)‖ ≤ ‖A.energyMomentum.projection G v‖ := by
  have hi : Integrable (fun x => A.translations.operator x v) ρ :=
    (integrable_const ‖v‖).mono' (A.translations.stronglyContinuous v).aestronglyMeasurable
      (ae_of_all _ (fun x => (A.translations.unitary x v).le))
  have he (x : Spacetime) :
      ‖A.energyMomentum.projection G (A.translations.operator x v)‖ =
        ‖A.energyMomentum.projection G v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← projection_mass _ hG, ← projection_mass _ hG, translated_diagonal ha]
  rw [averaged, ← ContinuousLinearMap.integral_comp_comm _ hi]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [he]
  simp

/-- If probability averages of the approximating vectors tend in norm to the
desired smeared vector, its diagonal measure satisfies the smearing inequality.
No continuity of the approximating measures as a family is required. -/
theorem dominated_of_averages (ha : A.W0) {a : ℕ → ℂ} (v : ℕ → H.carrier)
    (h : LaplaceLimit (fun k => A.energyMomentum.diagonal (v k)) a)
    (ρ : Measure Spacetime) [IsProbabilityMeasure ρ] {w : H.carrier}
    (hw : Tendsto (fun k => averaged A ρ (v k)) atTop (𝓝 w)) :
    Dominated (A.energyMomentum.diagonal w) (fun j => (diff a j).re) := by
  apply h.dominated_of_open
  intro G hG
  have hm := hG.measurableSet
  have ht := ENNReal.tendsto_ofReal
    ((((A.energyMomentum.projection G).continuous.tendsto w).comp hw).norm.pow 2)
  rw [← ofReal_measureReal (μ := A.energyMomentum.diagonal w), projection_mass _ hm,
    ← ht.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards with k
  rw [← ofReal_measureReal (μ := A.energyMomentum.diagonal (v k)), projection_mass _ hm]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    (averaged_projection ha ρ hm (v k)) 2)

end Smearing

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {u : T.Tag}

/-- A phase-by-phase approximation implies the exact compact moment hypothesis. -/
theorem moments_of_laplace (h : ∀ i : T.Character,
    ∃ μ, LaplaceLimit μ (sample T (some i) u)) : Moments T u := by
  intro i
  obtain ⟨μ, hμ⟩ := h i
  exact hμ.represent

section Tube
open YangMills.Reconstruction

private lemma pair_order (j : ℕ) : StrictMono (fun i => time (pair j i)) := by
  intro i k hik
  have hi : i = 0 := by omega
  have hk : k = 1 := by omega
  subst i k
  change (coordinate j 0 timeAxis : ℝ) < (coordinate j 1 timeAxis : ℝ)
  simp [coordinate]
  positivity

private def shifted (j : ℕ) (x : Points 2) :
    Hierarchy.ComplexTimes 2 × Hierarchy.SpatialPoints 2 :=
  (Hierarchy.complexShift 1 (fun i => time (pair j i)) x, Hierarchy.spatialPoints x)

private lemma shifted_cont (j : ℕ) : Continuous (shifted j) := by
  have hi (i : Fin 2) : Continuous (fun x : Points 2 => x i) := PiLp.continuous_apply 2 _ i
  have ht : Continuous time := PiLp.continuous_apply 2 _ timeAxis
  have hs : Continuous spatial := (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)
  exact (continuous_pi fun i => (Complex.continuous_ofReal.comp
    (ht.comp (hi i))).add continuous_const).prodMk (continuous_pi fun i => hs.comp (hi i))

private lemma shifted_ordered (j : ℕ) (x : Points 2) :
    shifted j x ∈ Hierarchy.orderedTube 2 ×ˢ univ := by
  refine ⟨?_, mem_univ _⟩
  simpa [Hierarchy.orderedTube, shifted, Hierarchy.complexShift] using pair_order j

private lemma shifted_zero (j : ℕ) : shifted j 0 =
    (Hierarchy.imaginaryTimes (pair j), Hierarchy.spatialPoints (pair j)) := by
  refine Prod.ext ?_ ?_
  · funext i
    simp [shifted, Hierarchy.complexShift, Hierarchy.imaginaryTimes, time]
  · ext i a
    change (0 : Points 2) i a.castSucc = (coordinate j i a.castSucc : ℝ)
    have ha : a.castSucc ≠ timeAxis := Fin.castSucc_ne_last a
    simp [coordinate, ha]

variable {i : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}

/-- The joint real spacetime perturbation x is added at imaginary times (0,j+1). -/
def tubePair (S : PhaseSource T i H A) (u : T.Tag) (j : ℕ) (x : Points 2) : ℝ :=
  (S.wave 2 (shifted j x).1 (shifted j x).2 (fun _ => T.toLabel u.1 u.2)).re

theorem tubePair_cont (S : PhaseSource T i H A) (u : T.Tag) (j : ℕ) :
    Continuous (tubePair S u j) :=
  Complex.continuous_re.comp ((S.continuous 2 (fun _ => T.toLabel u.1 u.2)).comp_continuous
    (shifted_cont j) (shifted_ordered j))

theorem tubePair_zero (S : PhaseSource T i H A) (u : T.Tag) (j : ℕ) :
    tubePair S u j 0 = (sample T (some i) u j).re := by
  rw [tubePair, shifted_zero]
  exact congrArg Complex.re (S.euclidean 2 (fun _ => u) (pair j) (pair_order j))

/-- A probability distribution on the pair of test variables supported in
shrinking neighborhoods of zero, and the spectral identity for the corresponding
smeared diagonal pairs at positive integer times. -/
structure TubeIdentity (S : PhaseSource T i H A) (u : T.Tag)
    (v : ℕ → H.carrier) (ρ : ℕ → Measure (Points 2)) : Prop where
  probability : ∀ k, IsProbabilityMeasure (ρ k)
  shrinks : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ᵐ x ∂ρ k, ‖x‖ < δ
  identity : ∀ j : ℕ, ∀ᶠ k in atTop,
    laplacePair (A.energyMomentum.diagonal (v k)) j = ∫ x, tubePair S u j x ∂ρ k

theorem TubeIdentity.laplace {S : PhaseSource T i H A} {v : ℕ → H.carrier}
    {ρ : ℕ → Measure (Points 2)} (h : TubeIdentity S u v ρ) :
    LaplaceLimit (fun k => A.energyMomentum.diagonal (v k)) (sample T (some i) u) := by
  refine ⟨fun k => A.energyMomentum.finite _, fun k => diagonal_nonnegative_energy S.axioms.w0 _,
    fun j => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (tubePair_cont S u j).continuousAt
    (ε/2) (half_pos hε)
  filter_upwards [h.shrinks δ hδ, h.identity j] with k hk he
  let := h.probability k
  have hf : ∀ᵐ x ∂ρ k, ‖tubePair S u j x - tubePair S u j 0‖ ≤ ε/2 := by
    filter_upwards [hk] with x hx
    rw [← dist_eq_norm]
    exact (hd (by rwa [dist_zero_right])).le
  have hi : Integrable (fun x => tubePair S u j x - tubePair S u j 0) (ρ k) :=
    (integrable_const (ε/2)).mono'
      ((tubePair_cont S u j).sub continuous_const).aestronglyMeasurable hf
  have hb := norm_integral_le_of_norm_le_const hf
  have hi' : Integrable (tubePair S u j) (ρ k) := by
    simp_rw [sub_eq_add_neg] at hi
    exact integrable_add_const_iff.mp hi
  rw [integral_sub hi' (integrable_const _)] at hb
  rw [he, dist_eq_norm, ← tubePair_zero S u j]
  exact lt_of_le_of_lt (by simpa using hb) (half_lt_self hε)

theorem moments_of_tube (P : Phases T)
    (h : ∀ i, ∃ v ρ, TubeIdentity (P.source i) u v ρ) : Moments T u := by
  apply moments_of_laplace
  intro i
  obtain ⟨v, ρ, h⟩ := h i
  exact ⟨_, h.laplace⟩

/-- The energy-density vector in any of the phases, evaluated at a test b. -/
def phaseEnergy (T : Hierarchy C) (Q : Σ H, WightmanTheory H T.labels)
    (b : YangMills.TestFunction) : Q.1.carrier :=
  (Q.2.fields.field (T.toLabel 4 (T.stress timeAxis timeAxis)) b Q.2.fields.vacuum).1

/-- Use the same tests to approximate a point insertion in every phase. -/
def EnergyPairs (P : Phases T) (b : ℕ → YangMills.TestFunction) : Prop :=
  ∀ i, ∃ ρ, TubeIdentity (P.source i) (density T)
    (fun k => phaseEnergy T (P.phaseTheory i) (b k)) ρ

variable {P : Phases T} {b : ℕ → YangMills.TestFunction}

theorem EnergyPairs.moments (h : EnergyPairs P b) : Moments T (density T) :=
  moments_of_tube P fun i => ⟨_, h i⟩

theorem EnergyPairs.selected (h : EnergyPairs P b) :
    LaplaceLimit (fun k => T.theory.energyMomentum.diagonal (energyVector T (b k)))
      (sample T (some T.selected) (density T)) := by
  obtain ⟨ρ, hp⟩ := h T.selected
  have he := hp.laplace
  rw [P.selectedTheory] at he
  exact he

theorem EnergyPairs.dominated (h : EnergyPairs P b)
    (σ : Measure Spacetime) [IsProbabilityMeasure σ] {f : YangMills.TestFunction}
    (hf : Tendsto (fun k => averaged T.theory σ (energyVector T (b k))) atTop
      (𝓝 (energyVector T f))) :
    Dominated (T.theory.energyMomentum.diagonal (energyVector T f))
      (D T (density T) T.selected) := by
  have h0 := (P.source T.selected).axioms.w0
  rw [P.selectedTheory] at h0
  exact dominated_of_averages (A := T.theory) h0 _ h.selected σ hf

/-- The threshold now requires only the finite Wilson estimate, the smeared
tube identity, and convergence in norm of probability averages of translates. -/
theorem StressTest.threshold_of_tube {o : ℕ → ℕ} {v : C.Token}
    (ht : StressTest o T v) (h : EnergyPairs P b)
    {m K : ℝ} (hw : FiniteBound C o v m K)
    (σ : Measure Spacetime) [IsProbabilityMeasure σ] {f : YangMills.TestFunction}
    (hf : Tendsto (fun k => averaged T.theory σ (energyVector T (b k))) atTop
      (𝓝 (energyVector T f))) :
    T.theory.energyMomentum.projection (Spectral.band m) (energyVector T f) = 0 :=
  ht.threshold h.moments m K hw f (h.dominated σ hf)

end Tube

end WilsonPair
