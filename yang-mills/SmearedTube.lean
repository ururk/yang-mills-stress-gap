import TubeBoundary

/-! The smeared phase wave is holomorphic in the upper half-plane by the
slice growth estimate. Its boundary value on real translations suffices to
identify every positive imaginary time sample. -/

noncomputable section
namespace WilsonPair
open YangMills YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

/-- Add a real time translation to the second slot of a two-point test. -/
def translatePair (x : Points 2) (t : ℝ) : Points 2 :=
  WithLp.toLp 2 fun i => x i + EuclideanSpace.single timeAxis (if i = 1 then t else 0)

def pairTimes (x : Points 2) (z : ℂ) : Hierarchy.ComplexTimes 2 :=
  fun i => (time (x i) : ℂ) + if i = 1 then z else 0

def pairHeight (r : ℝ) (i : Fin 2) : ℝ := if i = 1 then r else 0

lemma translatePair_space (x : Points 2) (t : ℝ) :
    Hierarchy.spatialPoints (translatePair x t) = Hierarchy.spatialPoints x := by
  ext i a
  simp [translatePair, Hierarchy.spatialPoints, spatial]

lemma pairTimes_eq (x : Points 2) (z : ℂ) :
    pairTimes x z = Hierarchy.complexShift 1 (pairHeight z.im) (translatePair x z.re) := by
  funext i
  by_cases hi : i = 1
  · simp [pairTimes, pairHeight, Hierarchy.complexShift, translatePair, time,
      hi, add_assoc, Complex.re_add_im]
  · simp [pairTimes, pairHeight, Hierarchy.complexShift, translatePair, time, hi]

lemma pairTimes_ordered (x : Points 2) {z : ℂ} (hz : z ∈ upper) :
    pairTimes x z ∈ Hierarchy.orderedTube 2 := by
  intro i j hij
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  simp [pairTimes, hi, hj]
  exact hz

lemma pairTimes_sample (x : Points 2) (j : ℕ) :
    pairTimes x (imaginarySample j) = Hierarchy.complexShift 1
      (fun i => time (pair j i)) x := by
  funext i
  have ht (k : Fin 2) : time (pair j k) = (coordinate j k timeAxis : ℝ) := rfl
  by_cases hi : i = 1 <;>
    simp [pairTimes, Hierarchy.complexShift, ht, imaginarySample, coordinate, hi]

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {i : T.Character}
    {H : HilbertSpace} {A : WightmanTheory H T.labels}

def pairIntegrand (S : PhaseSource T i H A) (u : T.Tag) (x : Points 2) (z : ℂ) : ℂ :=
  if 0 < z.im then
    S.wave 2 (pairTimes x z) (Hierarchy.spatialPoints x) (fun _ => T.toLabel u.1 u.2)
  else 0

lemma pairIntegrand_eq (S : PhaseSource T i H A) (u : T.Tag) (x : Points 2)
    {z : ℂ} (hz : z ∈ upper) :
    pairIntegrand S u x z =
      S.wave 2 (pairTimes x z) (Hierarchy.spatialPoints x) (fun _ => T.toLabel u.1 u.2) :=
  if_pos hz

lemma pairIntegrand_cont (S : PhaseSource T i H A) (u : T.Tag) (z : ℂ) :
    Continuous (fun x => pairIntegrand S u x z) := by
  by_cases hz : 0 < z.im
  · have he (k : Fin 2) : Continuous (fun x : Points 2 => x k) :=
      PiLp.continuous_apply 2 _ k
    have ht : Continuous time := PiLp.continuous_apply 2 _ timeAxis
    have hs : Continuous spatial := (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
      (continuous_pi fun j => PiLp.continuous_apply 2 _ j.castSucc)
    have hc : Continuous (fun x : Points 2 => (pairTimes x z, Hierarchy.spatialPoints x)) :=
      (continuous_pi fun j => (Complex.continuous_ofReal.comp
        (ht.comp (he j))).add continuous_const).prodMk (continuous_pi fun j => hs.comp (he j))
    simp_rw [pairIntegrand, if_pos hz]
    exact (S.continuous 2 _).comp_continuous hc
      (fun x => ⟨pairTimes_ordered x hz, mem_univ _⟩)
  · simp [pairIntegrand, hz]
    exact continuous_const

lemma pairIntegrand_diff (S : PhaseSource T i H A) (u : T.Tag) (x : Points 2) :
    DifferentiableOn ℂ (pairIntegrand S u x) upper := by
  have hd : Differentiable ℂ (pairTimes x) := by
    apply differentiable_pi.mpr
    intro j
    by_cases hj : j = 1 <;> simp [pairTimes, hj]
    fun_prop
  exact ((S.holomorphic 2 (fun _ => T.toLabel u.1 u.2) (Hierarchy.spatialPoints x)).comp
    hd.differentiableOn (fun _ hz => pairTimes_ordered x hz)).congr
      (fun z hz => pairIntegrand_eq S u x hz)

lemma pairIntegrand_bound (S : PhaseSource T i H A) (u : T.Tag) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, ∀ (x : Points 2) (z : ℂ), r ≤ z.im → ‖pairIntegrand S u x z‖ ≤ B := by
  obtain ⟨m,B,_,hb⟩ := S.sliceGrowth 2 (fun _ => T.toLabel u.1 u.2)
  refine ⟨B * (min r 1)⁻¹ ^ m, ?_⟩
  intro x z hz
  rw [pairIntegrand_eq S u x (hr.trans_le hz), pairTimes_eq, ← translatePair_space x z.re]
  refine hb (pairHeight z.im) _ ⟨lt_min hr one_pos, min_le_right _ _⟩ ?_ _
  intro a b hab
  have ha : a = 0 := by omega
  have hbb : b = 1 := by omega
  simpa [pairHeight, ha, hbb] using (min_le_left r 1).trans hz

def smearedWave (S : PhaseSource T i H A) (u : T.Tag) (ρ : Measure (Points 2)) (z : ℂ) : ℂ :=
  ∫ x, pairIntegrand S u x z ∂ρ

theorem smearedWave_diff (S : PhaseSource T i H A) (u : T.Tag)
    (ρ : Measure (Points 2)) [IsFiniteMeasure ρ] :
    DifferentiableOn ℂ (smearedWave S u ρ) upper := by
  refine upper_integral (ν := ρ) (pairIntegrand S u)
    (fun z => (pairIntegrand_cont S u z).aestronglyMeasurable) (pairIntegrand_diff S u) ?_
  intro r hr
  obtain ⟨B, hB⟩ := pairIntegrand_bound S u hr
  exact ⟨B, ae_of_all _ hB⟩

theorem smearedWave_sample (S : PhaseSource T i H A) (u : T.Tag)
    (ρ : Measure (Points 2)) [IsFiniteMeasure ρ] (j : ℕ) :
    (smearedWave S u ρ (imaginarySample j)).re = ∫ x, tubePair S u j x ∂ρ := by
  obtain ⟨B, hB⟩ := pairIntegrand_bound S u (show 0 < (imaginarySample j).im from
    imaginarySample_mem j)
  have hi : Integrable (fun x => pairIntegrand S u x (imaginarySample j)) ρ :=
    (integrable_const B).mono' (pairIntegrand_cont S u _).aestronglyMeasurable
      (ae_of_all _ fun x => hB x _ le_rfl)
  refine (integral_re hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [pairIntegrand_eq _ _ _ (imaginarySample_mem j), pairTimes_sample]
  rfl

/-- The real-translation boundary limit implies the full identity for
the approximating diagonal pairs. -/
theorem tubeIdentity_of_boundary (S : PhaseSource T i H A) (u : T.Tag)
    (v : ℕ → H.carrier) (ρ : ℕ → Measure (Points 2))
    (hp : ∀ k, IsProbabilityMeasure (ρ k))
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ᵐ x ∂ρ k, ‖x‖ < δ)
    (hb : ∀ k, ∀ t : ℝ, Tendsto (smearedWave S u (ρ k)) (𝓝[upper] (t : ℂ))
      (𝓝 (inner ℂ (v k) (A.translations.operator (EuclideanSpace.single timeAxis t) (v k))))) :
    TubeIdentity S u v ρ := by
  refine ⟨hp, hs, fun j => Eventually.of_forall fun k => ?_⟩
  let := hp k
  exact (laplace_of_tendsto S.axioms.w0 (v k) (smearedWave_diff S u (ρ k)) (hb k) j).trans
    (smearedWave_sample S u (ρ k) j)

end WilsonPair
