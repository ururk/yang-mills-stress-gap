import ProductTest
import Tube
import FieldTransfer
import SpatialAverage

/-! # Recovering a smeared stress vector from shrinking point tests

Translation averages commute at the level of tests by scalar convolution
and separation by point evaluations. Thus the approximation uses strong
continuity on a single fixed Hilbert vector, and requires no uniform bound
on the vectors associated with the shrinking tests. -/
noncomputable section
namespace WilsonPair

open YangMills StressGap MeasureTheory Filter Set
open scoped Topology InnerProductSpace

private abbrev Functional := YangMills.TestFunction →L[ℂ] ℂ

/-- The barycenter of a continuous Schwartz-valued function against a compactly
supported probability, constructed by simultaneous finite-dimensional tests. -/
private theorem weak_average (σ : Measure Spacetime) [IsProbabilityMeasure σ]
    {B : Set Spacetime} (hB : IsCompact B) (hσ : ∀ᵐ x ∂σ, x ∈ B)
    (F : Spacetime → YangMills.TestFunction) (hF : Continuous F) :
    ∃ q : YangMills.TestFunction, ∀ Λ : Functional,
      (∫ x, Λ (F x) ∂σ) = Λ q := by
  classical
  have : CompleteSpace YangMills.TestFunction := schwartz_complete
  let K := closure (convexHull ℝ (F '' B))
  have hk : IsCompact K := (hB.image hF).totallyBounded.convexHull.closure.isCompact_of_isClosed
    isClosed_closure
  have hc : Convex ℝ K := (convex_convexHull ℝ _).closure
  let t (Λ : Functional) := {q : YangMills.TestFunction | (∫ x, Λ (F x) ∂σ) = Λ q}
  have htcl (Λ : Functional) : IsClosed (t Λ) := isClosed_eq continuous_const Λ.continuous
  have hfin (u : Finset Functional) : (K ∩ ⋂ Λ ∈ u, t Λ).Nonempty := by
    let E : YangMills.TestFunction →L[ℂ] (u → ℂ) := ContinuousLinearMap.pi fun i => i.val
    have he : Convex ℝ (E '' K) := hc.linear_image (E.restrictScalars ℝ).toLinearMap
    have hf : Integrable (fun x => E (F x)) σ := by
      have hd := E.continuous.comp hF
      obtain ⟨R,hR⟩ := hB.exists_bound_of_continuousOn hd.continuousOn
      exact (integrable_const R).mono' hd.aestronglyMeasurable (hσ.mono hR)
    have ha : (∫ x, E (F x) ∂σ) ∈ E '' K := by
      refine he.integral_mem (hk.image E.continuous).isClosed ?_ hf
      filter_upwards [hσ] with x hx
      exact ⟨F x, subset_closure (subset_convexHull ℝ _ ⟨x, hx, rfl⟩), rfl⟩
    obtain ⟨q, hq, heq⟩ := ha
    refine ⟨q, hq, ?_⟩
    simp only [mem_iInter]
    intro Λ hΛ
    let i : u := ⟨Λ, hΛ⟩
    let ev : (u → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    change (∫ x, ev (E (F x)) ∂σ) = ev (E q)
    rw [ev.integral_comp_comm hf, heq]
  obtain ⟨q, _, hq⟩ := hk.inter_iInter_nonempty t htcl hfin
  exact ⟨q, fun Λ => mem_iInter.mp hq Λ⟩

private def evalTest (y : Spacetime) : Functional :=
  (BoundedContinuousFunction.evalCLM ℂ y).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ Spacetime ℂ)

private theorem weak_convolution
    (f g : YangMills.TestFunction) (σ ν : Measure Spacetime)
    [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hs : ∀ᵐ y ∂σ, y ∈ tsupport f) (hn : ∀ᵐ y ∂ν, y ∈ tsupport g)
    (hσ : ∀ u : Spacetime → ℂ, (∫ y, u y ∂σ) = ∫ y, f y * u y)
    (hν : ∀ u : Spacetime → ℂ, (∫ y, u y ∂ν) = ∫ y, g y * u y)
    (Λ : Functional) :
    (∫ x, Λ (SchwartzMap.compSubConstCLM ℂ x g) ∂σ) =
      ∫ x, Λ (SchwartzMap.compSubConstCLM ℂ x f) ∂ν := by
  obtain ⟨q, hq⟩ := weak_average σ hf hs _ (translate_continuous g)
  obtain ⟨r, hr⟩ := weak_average ν hg hn _ (translate_continuous f)
  suffices he : q = r by rw [hq, hr, he]
  ext1 y
  change evalTest y q = evalTest y r
  rw [← hq, ← hr, hσ, hν]
  change (∫ x : Spacetime, f x * g (y-x)) = (∫ x : Spacetime, g x * f (y-x))
  rw [← integral_sub_left_eq_self (fun x => g x * f (y-x)) volume y]
  simp_rw [sub_sub_cancel, mul_comm]

variable {H : HilbertSpace} {L : FieldLabels}

private theorem integrable_translate (A : WightmanTheory H L)
    (σ : Measure Spacetime) [IsProbabilityMeasure σ] (v : H.carrier) :
    Integrable (fun x => A.translations.operator x v) σ :=
  (integrable_const ‖v‖).mono' (A.translations.stronglyContinuous v).aestronglyMeasurable
    (ae_of_all _ fun x => (A.translations.unitary x v).le)

theorem averaged_tendsto (A : WightmanTheory H L)
    (σ : ℕ → Measure Spacetime) [∀ k, IsProbabilityMeasure (σ k)]
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ᵐ x ∂σ k, ‖x‖ < δ) (v : H.carrier) :
    Tendsto (fun k => averaged A (σ k) v) atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp
    ((A.translations.stronglyContinuous v).continuousAt (x := 0)) (ε/2) (half_pos hε)
  filter_upwards [hs δ hδ] with k hk
  have hf : ∀ᵐ x ∂σ k, ‖A.translations.operator x v - v‖ ≤ ε/2 := by
    filter_upwards [hk] with x hx
    rw [← dist_eq_norm]
    have he := hd (show dist x 0 < δ by rwa [dist_zero_right])
    rw [A.translations.identity, ContinuousLinearMap.id_apply] at he
    exact he.le
  have hb := norm_integral_le_of_norm_le_const hf
  rw [integral_sub (integrable_translate A (σ k) v) (integrable_const v)] at hb
  rw [averaged, dist_eq_norm]
  exact lt_of_le_of_lt (by simpa using hb) (half_lt_self hε)

variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}

private def stressCLM (T : Hierarchy C) (Q : Σ H, WightmanTheory H T.labels)
    (ha : Q.2.Axioms) : YangMills.TestFunction →L[ℂ] Q.1.carrier :=
  ⟨Q.2.fields.domain.subtype.comp
    ((Q.2.fields.field (energyLabel T)).flip Q.2.fields.vacuum),
    ha.w1.domain.tempered (energyLabel T) Q.2.fields.vacuum⟩

theorem averaged_commute (T : Hierarchy C) (Q : Σ H, WightmanTheory H T.labels)
    (ha : Q.2.Axioms) (hl : FixedLabels Q.2)
    (f g : YangMills.TestFunction) (σ ν : Measure Spacetime)
    [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hs : ∀ᵐ y ∂σ, y ∈ tsupport f) (hn : ∀ᵐ y ∂ν, y ∈ tsupport g)
    (hσ : ∀ u : Spacetime → ℂ, (∫ y, u y ∂σ) = ∫ y, f y * u y)
    (hν : ∀ u : Spacetime → ℂ, (∫ y, u y ∂ν) = ∫ y, g y * u y) :
    averaged Q.2 σ (phaseEnergy T Q g) = averaged Q.2 ν (phaseEnergy T Q f) := by
  apply ext_inner_left ℂ
  intro v
  let Λ := (innerSL ℂ v).comp (stressCLM T Q ha)
  have he (m : YangMills.TestFunction) (x : Spacetime) :
      Λ (SchwartzMap.compSubConstCLM ℂ x m) =
        innerSL ℂ v (Q.2.translations.operator x (phaseEnergy T Q m)) :=
    congrArg (innerSL ℂ v) (field_vacuum Q.2 ha.w2 hl x (energyLabel T) m)
  have h := weak_convolution f g σ ν hf hg hs hn hσ hν Λ
  simp_rw [he] at h
  rw [(innerSL ℂ v).integral_comp_comm (integrable_translate Q.2 σ _),
    (innerSL ℂ v).integral_comp_comm (integrable_translate Q.2 ν _)] at h
  exact h

private theorem smear_limit (T : Hierarchy C) (Q : Σ H, WightmanTheory H T.labels)
    (ha : Q.2.Axioms) (hl : FixedLabels Q.2)
    (f : YangMills.TestFunction) (hf : HasCompactSupport ⇑f)
    (hn : ∀ y, 0 ≤ (f y).re) (hrf : ∀ y, ((f y).re : ℂ) = f y) (hi : (∫ y, f y) = 1) :
    Tendsto (fun k => averaged Q.2 (testDensity f) (phaseEnergy T Q (b k))) atTop
      (𝓝 (phaseEnergy T Q f)) := by
  have : IsProbabilityMeasure (testDensity f) := density_prob f hn hi
  refine (averaged_tendsto Q.2 sigma sigma_shrink (phaseEnergy T Q f)).congr' ?_
  exact Eventually.of_forall fun k => (averaged_commute T Q ha hl f (b k)
    (testDensity f) (sigma k) hf (b_compact k) (density_support f) (density_support (b k))
    (density_integral f hn hrf) (sigma_integral k)).symm

/-- The same mollifier and the same probability measure work in every phase. -/
theorem phase_smear_tendsto (P : Reconstruction.Phases T) (i : T.Character)
    (f : YangMills.TestFunction) (hf : HasCompactSupport ⇑f)
    (hn : ∀ y, 0 ≤ (f y).re) (hrf : ∀ y, ((f y).re : ℂ) = f y) (hi : (∫ y, f y) = 1) :
    Tendsto (fun k => averaged (P.phaseTheory i).2 (testDensity f)
      (phaseEnergy T (P.phaseTheory i) (b k))) atTop
      (𝓝 (phaseEnergy T (P.phaseTheory i) f)) :=
  smear_limit T _ (P.source i).axioms (P.source i).translations f hf hn hrf hi

theorem phase_smear (P : Reconstruction.Phases T) (i : T.Character) :
    ∃ (f : YangMills.TestFunction) (σ : Measure Spacetime),
      HasCompactSupport ⇑f ∧ StressGap.AdmitsSpatialAverage f ∧ IsProbabilityMeasure σ ∧
      Tendsto (fun k => averaged (P.phaseTheory i).2 σ (phaseEnergy T (P.phaseTheory i) (b k)))
        atTop (𝓝 (phaseEnergy T (P.phaseTheory i) f)) := by
  obtain ⟨f, hf, hn, hrf, hi, ha⟩ := product_test
  exact ⟨f, testDensity f, hf, ha, density_prob f hn hi, phase_smear_tendsto P i f hf hn hrf hi⟩

theorem smear_tendsto (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (f : YangMills.TestFunction) (hf : HasCompactSupport ⇑f)
    (hn : ∀ y, 0 ≤ (f y).re) (hrf : ∀ y, ((f y).re : ℂ) = f y) (hi : (∫ y, f y) = 1) :
    Tendsto (fun k => averaged T.theory (testDensity f) (energyVector T (b k))) atTop
      (𝓝 (energyVector T f)) :=
  smear_limit T ⟨T.H,T.theory⟩ hr.axioms (fixed_selected P) f hf hn hrf hi

theorem smear (hr : T.Reconstructed) (P : Reconstruction.Phases T) :
    ∃ (f : YangMills.TestFunction) (σ : Measure Spacetime),
      HasCompactSupport ⇑f ∧ StressGap.AdmitsSpatialAverage f ∧ IsProbabilityMeasure σ ∧
      Tendsto (fun k => averaged T.theory σ (energyVector T (b k))) atTop
        (𝓝 (energyVector T f)) := by
  obtain ⟨f, hf, hn, hrf, hi, ha⟩ := product_test
  exact ⟨f, testDensity f, hf, ha, density_prob f hn hi, smear_tendsto hr P f hf hn hrf hi⟩

end WilsonPair
