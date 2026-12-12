import JointBoundary
import ApproxIdentity

/-! Reality of the energy-density samples at positive integer separations.
The spectral continuation is real on the positive imaginary axis and joint
continuity passes this property through the shrinking test averages. -/

noncomputable section
namespace WilsonPair
open YangMills YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

private lemma imaginary_real {H : HilbertSpace} {L : FieldLabels} {A : WightmanTheory H L}
    (ha : A.W0) (v : H.carrier) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F upper)
    (hb : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ))
      (𝓝 (inner ℂ v (A.translations.operator (EuclideanSpace.single timeAxis t) v))))
    (j : ℕ) : (F (imaginarySample j)).im = 0 := by
  classical
  let G := spectralTube (A.energyMomentum.diagonal v)
  have he := diagonal_nonnegative_energy ha v
  have hg : ContinuousOn G upperClosed := spectralTube_cont he
  have hp (z : ℂ) (hz : z ∈ upper) : upper.piecewise F G z = F z :=
    piecewise_eq_of_mem upper F G hz
  have hn (z : ℂ) (hz : z ∈ frontier upper) : upper.piecewise F G z = G z := by
    have him : 0 = z.im := frontier_lt_subset_eq continuous_const Complex.continuous_im hz
    exact piecewise_eq_of_notMem upper F G (show ¬ 0 < z.im by linarith)
  have hc : ContinuousOn (upper.piecewise F G) upperClosed := by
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
  have hu := upper_unique (hd.congr hp) hc (spectralTube_diff he) hg
    (fun t => piecewise_eq_of_notMem upper F G (show (t : ℂ) ∉ upper by simp [upper]))
  rw [← hp _ (imaginarySample_mem j), hu (imaginarySample_mem j)]
  exact congrArg Complex.im (spectralTube_imaginary _ j)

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

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

private lemma point_integrand {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {i : T.Character} (S : PhaseSource T i H A) (j : ℕ) :
    pairIntegrand S (density T) 0 (imaginarySample j) =
      sample T (some i) (density T) j := by
  have hord : StrictMono (fun k => time (pair j k)) := by
    intro k l hkl
    have hk : k = 0 := by omega
    have hl : l = 1 := by omega
    subst k l
    change (coordinate j 0 timeAxis : ℝ) < (coordinate j 1 timeAxis : ℝ)
    simp [coordinate]
    positivity
  have ht : Hierarchy.complexShift 1 (fun k => time (pair j k)) 0 =
      Hierarchy.imaginaryTimes (pair j) := by
    funext k
    simp [Hierarchy.complexShift, Hierarchy.imaginaryTimes, time]
  have hs : Hierarchy.spatialPoints (0 : Points 2) = Hierarchy.spatialPoints (pair j) := by
    ext k a
    change (0 : Points 2) k a.castSucc = (coordinate j k a.castSucc : ℝ)
    have ha : a.castSucc ≠ timeAxis := Fin.castSucc_ne_last a
    simp [coordinate, ha]
  rw [pairIntegrand_eq _ _ _ (imaginarySample_mem j), pairTimes_sample, ht, hs]
  exact S.euclidean 2 (fun _ => density T) (pair j) hord

theorem phase_real (P : Phases T) (i : T.Character) (j : ℕ) :
    (sample T (some i) (density T) j).im = 0 := by
  let S := P.source i
  let F := fun k => smearedWave S (density T) (rho k) (imaginarySample j)
  have hlim : Tendsto F atTop (𝓝 (sample T (some i) (density T) j)) := by
    rw [← point_integrand S j]
    exact concentration _ (pairIntegrand_cont S (density T) (imaginarySample j))
  have hz (k : ℕ) : (F k).im = 0 :=
    imaginary_real S.axioms.w0 (phaseEnergy T (P.phaseTheory i) (b k))
      (smearedWave_diff S (density T) (rho k))
      (energy_boundary S (b k) (rho k) (rho_def k) (b_nonneg k) (b_real k)) j
  exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hz k).symm))

theorem mixture_real (hr : T.Reconstructed) (P : Phases T) (j : ℕ) :
    (sample T none (density T) j).im = 0 := by
  let := hr.normalized
  have hi : Integrable (fun i => sample T (some i) (density T) j) T.phaseMeasure :=
    (cont hr (density T) j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ i, sample T (some i) (density T) j ∂T.phaseMeasure) =
      sample T none (density T) j :=
    hr.mixture (fun _ : Fin 2 => density T) (pair j) (separated_pair j)
  rw [← he]
  refine (integral_im hi).symm.trans ?_
  change (∫ i, (sample T (some i) (density T) j).im ∂T.phaseMeasure) = 0
  simp [phase_real P]

theorem phase_diff_real (P : Phases T) (i : T.Character) (j : ℕ) :
    (diff (sample T (some i) (density T)) j).im = 0 := by
  simp [diff, phase_real P]

theorem mixture_diff_real (hr : T.Reconstructed) (P : Phases T) (j : ℕ) :
    (diff (sample T none (density T)) j).im = 0 := by
  simp [diff, mixture_real hr P]

/-- The compact representation identifies the entire complex sample. -/
theorem phase_moments (P : Phases T) (i : T.Character) :
    ∃ σ : Measure Interval, IsFiniteMeasure σ ∧ ∀ j : ℕ,
      sample T (some i) (density T) j = ((∫ x, (x : ℝ)^j ∂σ : ℝ) : ℂ) := by
  obtain ⟨σ,hσ,he⟩ :=
    (energyPairs_of_density P b rho rho_prob rho_shrink rho_def b_nonneg b_real).moments i
  exact ⟨σ,hσ,fun j => Complex.ext (he j) (phase_real P i j)⟩

end WilsonPair
