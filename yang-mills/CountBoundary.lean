import StressGap

/-! Two independently translated real stress insertions. The real boundary
is a matrix element between translated vectors. The imaginary samples
converge to the two-point correlation with both spatial offsets. -/
noncomputable section
namespace Count
open YangMills YangMills.Reconstruction WilsonPair MeasureTheory Filter Set
open scoped Topology InnerProductSpace SchwartzMap ENNReal

def xAt (r : ℝ) : Spacetime := EuclideanSpace.single (0 : Axis) r

def bAt (r : ℝ) (k : ℕ) : YangMills.TestFunction :=
  SchwartzMap.compSubConstCLM ℂ (xAt r) (b k)

def offset (r s : ℝ) : Points 2 :=
  WithLp.toLp 2 fun i : Fin 2 => if i = 1 then xAt s else xAt r

def rhoAt (r s : ℝ) (k : ℕ) : Measure (Points 2) :=
  (rho k).map (fun x => x + offset r s)

instance rhoAt_prob (r s : ℝ) (k : ℕ) : IsProbabilityMeasure (rhoAt r s k) :=
  Measure.isProbabilityMeasure_map (μ := rho k) (show AEMeasurable (fun x => x + offset r s) (rho k) by fun_prop)

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {i : T.Character}
    {H : HilbertSpace} {A : WightmanTheory H T.labels}

theorem offset_time (r s : ℝ) (n : Fin 2) : time (offset r s n) = 0 := by
  have ha : timeAxis ≠ 0 := by decide
  by_cases hn : n = 1 <;> simp [offset, time, xAt, ha, hn]

theorem offset_order (r s : ℝ) (j : ℕ) :
    StrictMono (fun k : Fin 2 => time ((pair j + offset r s) k)) := by
  have he (k : Fin 2) : time ((pair j + offset r s) k) =
      (coordinate j k timeAxis : ℝ) := by
    change (coordinate j k timeAxis : ℝ) + time (offset r s k) = _
    rw [offset_time, add_zero]
  simp_rw [he]
  intro k l hkl
  have hk : k = 0 := by omega
  have hl : l = 1 := by omega
  subst k l
  simp [coordinate]
  positivity

private lemma point_integrand (S : PhaseSource T i H A) (r s : ℝ) (j : ℕ) :
    pairIntegrand S (density T) (offset r s) (imaginarySample j) =
      T.correlation (some i) (fun _ => density T) (pair j + offset r s) := by
  have ht : Hierarchy.complexShift 1 (fun k => time (pair j k)) (offset r s) =
      Hierarchy.imaginaryTimes (pair j + offset r s) := by
    have he (k : Fin 2) : time ((pair j + offset r s) k) = time (pair j k) := by
      change time (pair j k) + time (offset r s k) = _
      rw [offset_time, add_zero]
    funext k
    simp only [Hierarchy.complexShift, Hierarchy.imaginaryTimes, he, offset_time]
    simp
  have hs : Hierarchy.spatialPoints (offset r s) =
      Hierarchy.spatialPoints (pair j + offset r s) := by
    ext k a
    change offset r s k a.castSucc =
      (coordinate j k a.castSucc : ℝ) + offset r s k a.castSucc
    have ha : a.castSucc ≠ timeAxis := Fin.castSucc_ne_last a
    simp [coordinate, ha]
  rw [pairIntegrand_eq _ _ _ (imaginarySample_mem j), pairTimes_sample, ht, hs]
  exact S.euclidean 2 (fun _ => density T) _ (offset_order r s j)

private lemma concentration (f : Points 2 → ℂ) (hf : Continuous f) :
    Tendsto (fun k => ∫ x, f x ∂rho k) atTop (𝓝 (f 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) (ε/2) (half_pos hε)
  filter_upwards [rho_shrink δ hδ] with k hk
  have hb : ∀ᵐ x ∂rho k, ‖f x - f 0‖ ≤ ε/2 := by
    filter_upwards [hk] with x hx
    rw [← dist_eq_norm]
    exact (hd (by rwa [dist_zero_right])).le
  have hi : Integrable (fun x => f x - f 0) (rho k) :=
    (integrable_const (ε/2)).mono' (hf.sub continuous_const).aestronglyMeasurable hb
  have hi' : Integrable f (rho k) := by
    simp_rw [sub_eq_add_neg] at hi
    exact integrable_add_const_iff.mp hi
  have he := norm_integral_le_of_norm_le_const hb
  rw [integral_sub hi' (integrable_const _)] at he
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (by simpa using he) (half_lt_self hε)

theorem sample_complex (S : PhaseSource T i H A) (r s : ℝ) (j : ℕ) :
    Tendsto (fun k => smearedWave S (density T) (rhoAt r s k) (imaginarySample j)) atTop
      (𝓝 (T.correlation (some i) (fun _ => density T) (pair j + offset r s))) := by
  let f := fun x => pairIntegrand S (density T) x (imaginarySample j)
  have hc : Continuous f := pairIntegrand_cont _ _ _
  have h := concentration (fun x => f (x + offset r s))
    (hc.comp (continuous_id.add continuous_const))
  rw [zero_add] at h
  rw [← point_integrand S r s j]
  refine h.congr' (Eventually.of_forall fun k => ?_)
  exact (integral_map (show AEMeasurable (fun x => x + offset r s) (rho k) by fun_prop)
    hc.aestronglyMeasurable).symm

theorem sample_limit (S : PhaseSource T i H A) (r s : ℝ) (j : ℕ) :
    Tendsto (fun k => (smearedWave S (density T) (rhoAt r s k) (imaginarySample j)).re) atTop
      (𝓝 (T.correlation (some i) (fun _ => density T) (pair j + offset r s)).re) :=
  (Complex.continuous_re.tendsto _).comp (sample_complex S r s j)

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

theorem bump_energy_shift (S : PhaseSource T i H A) (r : ℝ) (k : ℕ) :
    A.translations.operator (xAt r) (phaseEnergy T ⟨H,A⟩ (b k)) =
      phaseEnergy T ⟨H,A⟩ (bAt r k) :=
  translated_vacuum_field S (T.toLabel 4 (T.stress timeAxis timeAxis)) _ _

private lemma translated_surface (S : PhaseSource T i H A) (u v : YangMills.TestFunction)
    (hr : ∀ x, ((u x).re : ℂ) = u x) (f : JointTest 2)
    (hf : ∀ x, f x = Hierarchy.tensorTest (twoTests u v) x) (t : ℝ) :
    S.surface 2 (fun _ => T.toLabel 4 (T.stress timeAxis timeAxis))
      (SchwartzMap.compSubConstCLM ℂ (displacement t) f) =
    inner ℂ (phaseEnergy T ⟨H,A⟩ u) (A.translations.operator (EuclideanSpace.single timeAxis t)
      (phaseEnergy T ⟨H,A⟩ v)) := by
  let l := T.toLabel 4 (T.stress timeAxis timeAxis)
  let c := SchwartzMap.compSubConstCLM ℂ (EuclideanSpace.single timeAxis t) v
  obtain ⟨q, hq, hv⟩ := S.tensor 2 (fun _ => l) (twoTests u c)
  have he : SchwartzMap.compSubConstCLM ℂ (displacement t) f = q := by
    ext x
    rw [SchwartzMap.compSubConstCLM_apply, hf, hq, twoTests_apply, twoTests_apply]
    have hz : (EuclideanSpace.single timeAxis 0 : Spacetime) = 0 := by
      ext a
      simp [PiLp.single_apply]
    simp [displacement, translatePair, c, hz]
  rw [he, hv]
  change _ = inner ℂ (A.fields.field l u A.fields.vacuum).1
    (A.translations.operator _ (A.fields.field l v A.fields.vacuum).1)
  have hl : A.adjointLabel l = l := energy_label_adjoint S
  rw [translated_vacuum_field S, S.axioms.w1.adjoint, hl, real_conjugate hr]
  simp [FieldSystem.vacuumExpectation, FieldSystem.vector, List.ofFn_succ, twoTests, c]

private lemma shifted_density (S : PhaseSource T i H A) (r s : ℝ) (k : ℕ) (f : JointTest 2)
    (hf : ∀ x, f x = Hierarchy.tensorTest (twoTests (bAt r k) (bAt s k)) x) :
    smearedWave S (density T) (rhoAt r s k) =
      (fun z => ∫ x, pairIntegrand S (density T) x z * f x) := by
  have hm : Measurable (fun x : Points 2 =>
      ENNReal.ofReal (((b k) (x 0)).re * ((b k) (x 1)).re)) := by
    have he (n : Fin 2) : Continuous (fun x : Points 2 => x n) := PiLp.continuous_apply 2 _ n
    exact ((Complex.continuous_re.comp ((b k).continuous.comp (he 0))).mul
      (Complex.continuous_re.comp ((b k).continuous.comp (he 1)))).measurable.ennreal_ofReal
  funext z
  rw [smearedWave, rhoAt,
    integral_map (by fun_prop) (pairIntegrand_cont S (density T) z).aestronglyMeasurable,
    rho_def, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_add_right_eq_self (fun x => pairIntegrand S (density T) x z * f x) (offset r s)]
  apply integral_congr_ae
  filter_upwards with x
  have hr : bAt r k ((x + offset r s) 0) = b k (x 0) := by
    change b k (x 0 + xAt r - xAt r) = _
    rw [add_sub_cancel_right]
  have hs : bAt s k ((x + offset r s) 1) = b k (x 1) := by
    change b k (x 1 + xAt s - xAt s) = _
    rw [add_sub_cancel_right]
  rw [hf, twoTests_apply, hr, hs, ENNReal.toReal_ofReal (mul_nonneg (b_nonneg k _) (b_nonneg k _)),
    Complex.real_smul, Complex.ofReal_mul, b_real, b_real, mul_comm]

theorem energy_boundary (S : PhaseSource T i H A) (r s : ℝ) (k : ℕ) (t : ℝ) :
    Tendsto (smearedWave S (density T) (rhoAt r s k)) (𝓝[upper] (t : ℂ))
      (𝓝 (inner ℂ (A.translations.operator (xAt r) (phaseEnergy T ⟨H,A⟩ (b k)))
        (A.translations.operator (EuclideanSpace.single timeAxis t)
          (A.translations.operator (xAt s) (phaseEnergy T ⟨H,A⟩ (b k)))))) := by
  obtain ⟨f,hf,_⟩ := S.tensor 2 (fun _ => T.toLabel 4 (T.stress timeAxis timeAxis))
    (twoTests (bAt r k) (bAt s k))
  have hr : ∀ x, ((bAt r k x).re : ℂ) = bAt r k x := fun x => b_real k (x - xAt r)
  rw [shifted_density S r s k f hf, bump_energy_shift S r k, bump_energy_shift S s k,
    ← translated_surface S _ _ hr f hf]
  exact joint_boundary S (density T) f t

end Count
