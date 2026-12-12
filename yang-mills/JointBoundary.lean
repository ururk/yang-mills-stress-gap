import SmearedTube
import TranslateGrowth
import SchwartzComplete

/-! Joint convergence at the real edge of the two-point tube.
The slice functionals act on all joint Schwartz tests. Their pointwise
boundary convergence gives equicontinuity along every convergent sequence. -/

noncomputable section
namespace WilsonPair
open YangMills YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace SchwartzMap ENNReal

private lemma moving_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → 𝓢(E, ℂ) →L[ℂ] ℂ) (G : 𝓢(E, ℂ) →L[ℂ] ℂ)
    (h : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x)))
    {u : ℕ → 𝓢(E, ℂ)} {x : 𝓢(E, ℂ)} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => F n (u n)) atTop (𝓝 (G x)) := by
  have : BaireSpace 𝓢(E, ℂ) := StressGap.schwartz_baire
  have he := (PolynormableSpace.banach_steinhaus (𝓕 := F)
    (fun y => (h y).isVonNBounded_range ℂ)).equicontinuous x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he' := Metric.equicontinuousAt_iff_right.mp he (ε/2) (half_pos hε)
  filter_upwards [hu.eventually he', Metric.tendsto_nhds.mp (h x) _ (half_pos hε)] with n hn hm
  have hn' : dist (F n x) (F n (u n)) < ε/2 := hn n
  rw [dist_comm] at hn'
  exact (dist_triangle _ (F n x) _).trans_lt (by linarith)

def displacement (t : ℝ) : Points 2 := translatePair 0 t

lemma displacement_cont : Continuous displacement := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => Spacetime)).comp (continuous_pi ?_)
  intro i
  refine Continuous.add continuous_const ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp (continuous_pi ?_)
  intro a
  change Continuous (fun t : ℝ => (EuclideanSpace.single timeAxis
    (if i = 1 then t else 0) : Spacetime) a)
  by_cases hi : i = 1 <;> by_cases ha : a = timeAxis <;> simp [PiLp.single_apply, ha, hi] <;>
    fun_prop

lemma translatePair_add (x : Points 2) (t : ℝ) :
    translatePair x t = x + displacement t := by
  ext i a
  simp [translatePair, displacement]

lemma pairHeight_strict : StrictMono (pairHeight 1) := by
  intro i j hij
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  simp [pairHeight, hi, hj]

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {i : T.Character}
    {H : HilbertSpace} {A : WightmanTheory H T.labels}

private def baseWave (S : PhaseSource T i H A) (u : T.Tag) (r : ℝ) (x : Points 2) :=
  pairIntegrand S u x ((r : ℂ) * Complex.I)

private lemma baseWave_memLp (S : PhaseSource T i H A) (u : T.Tag) (r : ℝ) :
    MemLp (baseWave S u r) ∞ volume := by
  have hm : AEStronglyMeasurable (baseWave S u r) volume :=
    (pairIntegrand_cont S u _).aestronglyMeasurable
  by_cases hr : 0 < r
  · obtain ⟨B,hB⟩ := pairIntegrand_bound S u hr
    exact memLp_top_of_bound hm B (ae_of_all _ fun x => hB x _ (by simp))
  · exact memLp_top_of_bound hm 0 (ae_of_all _ fun x => by simp [baseWave, pairIntegrand, hr])

private def sliceFunctional (S : PhaseSource T i H A) (u : T.Tag) (r : ℝ) :
    JointTest 2 →L[ℂ] ℂ :=
  Lp.toTemperedDistribution ((baseWave_memLp S u r).toLp _)

private lemma sliceFunctional_apply (S : PhaseSource T i H A) (u : T.Tag) (r : ℝ)
    (f : JointTest 2) :
    sliceFunctional S u r f = ∫ x, baseWave S u r x * f x := by
  change Lp.toTemperedDistribution ((baseWave_memLp S u r).toLp _) f = _
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(baseWave_memLp S u r).coeFn_toLp] with x hx
  rw [hx, smul_eq_mul, mul_comm]

private lemma baseWave_eq (S : PhaseSource T i H A) (u : T.Tag) {r : ℝ} (hr : 0 < r)
    (x : Points 2) : baseWave S u r x =
      S.wave 2 (Hierarchy.complexShift r (pairHeight 1) x) (Hierarchy.spatialPoints x)
        (fun _ => T.toLabel u.1 u.2) := by
  have he : pairTimes x (r * Complex.I) = Hierarchy.complexShift r (pairHeight 1) x := by
    funext j
    by_cases hj : j = 1 <;> simp [pairTimes, Hierarchy.complexShift, pairHeight, hj]
  rw [baseWave, pairIntegrand_eq _ _ _ (by simpa [upper] using hr), he]

private lemma sliceFunctional_tendsto (S : PhaseSource T i H A) (u : T.Tag) (f : JointTest 2) :
    Tendsto (fun r => sliceFunctional S u r f) (𝓝[>] 0)
      (𝓝 (S.surface 2 (fun _ => T.toLabel u.1 u.2) f)) := by
  refine (S.boundary 2 _ (pairHeight 1) pairHeight_strict f).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [sliceFunctional_apply]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [baseWave_eq S u hr x])

private lemma shifted_slice (S : PhaseSource T i H A) (u : T.Tag) (f : JointTest 2)
    {z : ℂ} (hz : z ∈ upper) :
    (∫ x, pairIntegrand S u x z * f x) =
      sliceFunctional S u z.im (SchwartzMap.compSubConstCLM ℂ (displacement z.re) f) := by
  rw [sliceFunctional_apply, ← integral_add_right_eq_self
    (fun x => baseWave S u z.im x * SchwartzMap.compSubConstCLM ℂ (displacement z.re) f x)
    (displacement z.re)]
  apply integral_congr_ae
  filter_upwards with x
  rw [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, baseWave_eq S u hz,
    ← translatePair_add, translatePair_space, pairIntegrand_eq _ _ _ hz, pairTimes_eq]
  have he : Hierarchy.complexShift 1 (pairHeight z.im) (translatePair x z.re) =
      Hierarchy.complexShift z.im (pairHeight 1) (translatePair x z.re) := by
    funext j
    by_cases hj : j = 1 <;> simp [Hierarchy.complexShift, pairHeight, hj]
  rw [he]

/-- Vertical convergence on each joint test yields convergence from any
direction within the tube, evaluated at the translated boundary test. -/
theorem joint_boundary (S : PhaseSource T i H A) (u : T.Tag) (f : JointTest 2) (t : ℝ) :
    Tendsto (fun z => ∫ x, pairIntegrand S u x z * f x) (𝓝[upper] (t : ℂ))
      (𝓝 (S.surface 2 (fun _ => T.toLabel u.1 u.2)
        (SchwartzMap.compSubConstCLM ℂ (displacement t) f))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro z hz
  obtain ⟨hc, hu⟩ := tendsto_nhdsWithin_iff.mp hz
  have hi : Tendsto (fun n => (z n).im) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [Function.comp_def] using (Complex.continuous_im.tendsto _).comp hc, hu⟩
  have hr : Tendsto (fun n => (z n).re) atTop (𝓝 t) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hc
  have htest := ((StressGap.translate_continuous_schwartz f).comp displacement_cont).tendsto t
  refine (moving_test (fun n => sliceFunctional S u (z n).im) _
    (fun φ => (sliceFunctional_tendsto S u φ).comp hi) (htest.comp hr)).congr' ?_
  filter_upwards [hu] with n hn
  exact (shifted_slice S u f hn).symm

private def twoTests (b c : YangMills.TestFunction) (k : Fin 2) : YangMills.TestFunction :=
  if k = 1 then c else b

private lemma twoTests_apply (b c : YangMills.TestFunction) (x : Points 2) :
    Hierarchy.tensorTest (twoTests b c) x = b (x 0) * c (x 1) := by
  simp [Hierarchy.tensorTest, Fin.prod_univ_two, twoTests]

private lemma energy_label_adjoint (S : PhaseSource T i H A) :
    A.adjointLabel (T.toLabel 4 (T.stress timeAxis timeAxis)) =
      T.toLabel 4 (T.stress timeAxis timeAxis) := by
  simpa [minkowskiStress, wickAxis, Complex.I_mul_I] using S.stressAdjoint timeAxis timeAxis

private lemma real_conjugate {b : YangMills.TestFunction} (hr : ∀ x, ((b x).re : ℂ) = b x) :
    conjugateTest b = b := by
  ext x
  change (starRingEnd ℂ) (b x) = b x
  rw [← hr x, Complex.conj_ofReal]

private lemma translated_vacuum_field (S : PhaseSource T i H A) (l : T.labels.carrier)
    (b : YangMills.TestFunction) (x : Spacetime) :
    A.translations.operator x (A.fields.field l b A.fields.vacuum).1 =
      (A.fields.field l (SchwartzMap.compSubConstCLM ℂ x b) A.fields.vacuum).1 := by
  rw [← A.translationCompatibility, S.axioms.w2.fieldCovariance, S.translations,
    StressGap.translate_onTests]
  have he : (⟨A.poincare.onStates (A.poincare.pureTranslation x) A.fields.vacuum.1,
      S.axioms.w2.domainInvariant _ A.fields.vacuum.property⟩ : A.fields.domain) =
      A.fields.vacuum := Subtype.ext (S.axioms.w2.vacuumInvariant _)
  rw [he]

private lemma translated_surface (S : PhaseSource T i H A) (b : YangMills.TestFunction)
    (hr : ∀ x, ((b x).re : ℂ) = b x) (f : JointTest 2)
    (hf : ∀ x, f x = Hierarchy.tensorTest (twoTests b b) x) (t : ℝ) :
    S.surface 2 (fun _ => T.toLabel 4 (T.stress timeAxis timeAxis))
      (SchwartzMap.compSubConstCLM ℂ (displacement t) f) =
    inner ℂ (phaseEnergy T ⟨H, A⟩ b) (A.translations.operator (EuclideanSpace.single timeAxis t)
      (phaseEnergy T ⟨H, A⟩ b)) := by
  let l := T.toLabel 4 (T.stress timeAxis timeAxis)
  let c := SchwartzMap.compSubConstCLM ℂ (EuclideanSpace.single timeAxis t) b
  obtain ⟨q, hq, hv⟩ := S.tensor 2 (fun _ => l) (twoTests b c)
  have he : SchwartzMap.compSubConstCLM ℂ (displacement t) f = q := by
    ext x
    rw [SchwartzMap.compSubConstCLM_apply, hf, hq, twoTests_apply, twoTests_apply]
    have hz : (EuclideanSpace.single timeAxis 0 : Spacetime) = 0 := by
      ext a
      simp [PiLp.single_apply]
    simp [displacement, translatePair, c, hz]
  rw [he, hv]
  change _ = inner ℂ (A.fields.field l b A.fields.vacuum).1
    (A.translations.operator _ (A.fields.field l b A.fields.vacuum).1)
  have hl : A.adjointLabel l = l := energy_label_adjoint S
  rw [translated_vacuum_field S, S.axioms.w1.adjoint, hl, real_conjugate hr]
  simp [FieldSystem.vacuumExpectation, FieldSystem.vector, List.ofFn_succ, twoTests, c]

private lemma smearedWave_density (S : PhaseSource T i H A) (b : YangMills.TestFunction)
    (ρ : Measure (Points 2))
    (hd : ρ = volume.withDensity (fun x : Points 2 =>
      ENNReal.ofReal ((b (x 0)).re * (b (x 1)).re)))
    (hn : ∀ x, 0 ≤ (b x).re) (hr : ∀ x, ((b x).re : ℂ) = b x) (f : JointTest 2)
    (hf : ∀ x, f x = Hierarchy.tensorTest (twoTests b b) x) :
    smearedWave S (density T) ρ =
      (fun z => ∫ x, pairIntegrand S (density T) x z * f x) := by
  subst ρ
  have hm : Measurable (fun x : Points 2 => ENNReal.ofReal ((b (x 0)).re * (b (x 1)).re)) := by
    have he (k : Fin 2) : Continuous (fun x : Points 2 => x k) := PiLp.continuous_apply 2 _ k
    exact ((Complex.continuous_re.comp (b.continuous.comp (he 0))).mul
      (Complex.continuous_re.comp (b.continuous.comp (he 1)))).measurable.ennreal_ofReal
  funext z
  rw [smearedWave, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [hf, twoTests_apply, ENNReal.toReal_ofReal (mul_nonneg (hn _) (hn _)),
    Complex.real_smul, Complex.ofReal_mul, hr, hr, mul_comm]

/-- The real boundary of a pair of identical real test insertions is given by
the translation correlation of the actual energy-density vector. -/
theorem energy_boundary (S : PhaseSource T i H A) (b : YangMills.TestFunction)
    (ρ : Measure (Points 2))
    (hd : ρ = volume.withDensity (fun x : Points 2 =>
      ENNReal.ofReal ((b (x 0)).re * (b (x 1)).re)))
    (hn : ∀ x, 0 ≤ (b x).re) (hr : ∀ x, ((b x).re : ℂ) = b x) (t : ℝ) :
    Tendsto (smearedWave S (density T) ρ) (𝓝[upper] (t : ℂ))
      (𝓝 (inner ℂ (phaseEnergy T ⟨H,A⟩ b)
        (A.translations.operator (EuclideanSpace.single timeAxis t)
          (phaseEnergy T ⟨H,A⟩ b)))) := by
  obtain ⟨f,hf,_⟩ := S.tensor 2 (fun _ => T.toLabel 4 (T.stress timeAxis timeAxis)) (twoTests b b)
  rw [smearedWave_density S b ρ hd hn hr f hf, ← translated_surface S b hr f hf]
  exact joint_boundary S (density T) f t

/-- Positive normalized joint densities with shrinking support supply every phase's
exact energy-pair moment input. All analytic hypotheses come from the phase data. -/
theorem energyPairs_of_density (P : Phases T)
    (b : ℕ → YangMills.TestFunction) (ρ : ℕ → Measure (Points 2))
    (hp : ∀ k, IsProbabilityMeasure (ρ k))
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ᵐ x ∂ρ k, ‖x‖ < δ)
    (hd : ∀ k, ρ k = volume.withDensity (fun x : Points 2 =>
      ENNReal.ofReal ((b k (x 0)).re * (b k (x 1)).re)))
    (hn : ∀ k x, 0 ≤ (b k x).re) (hr : ∀ k x, ((b k x).re : ℂ) = b k x) :
    EnergyPairs P b := by
  intro i
  refine ⟨ρ, tubeIdentity_of_boundary (P.source i) (density T) _ ρ hp hs ?_⟩
  exact fun k t => energy_boundary (P.source i) (b k) (ρ k) (hd k) (hn k) (hr k) t

end WilsonPair
