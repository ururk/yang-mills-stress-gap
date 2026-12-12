import WeakOrbit
import WardLetter
import LocalWord

/-! Leibniz rule for translated words of unbounded fields. In the term
containing the derivative of the inner vector, move the moving outer field
to a fixed test vector by the adjoint law. -/
noncomputable section
namespace StressGap
open YangMills Filter
open scoped Topology ComplexConjugate

variable {H : HilbertSpace} {L : FieldLabels}

def FixedLabels (A : WightmanTheory H L) : Prop :=
  ∀ (x : Spacetime) (l : L.carrier), A.poincare.onLabels (A.poincare.pureTranslation x) l = l

lemma adjoint_right {A : WightmanTheory H L} (hw : A.W1) (l : L.carrier)
    (m : YangMills.TestFunction) (y v : A.fields.domain) :
    inner ℂ y.val (A.fields.field l m v).val =
      inner ℂ (A.fields.field (A.adjointLabel l) (conjugateTest m) y).val v.val := by
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (hw.adjoint l m v y)

lemma flow_covariance (A : WightmanTheory H L) (hw : A.W2) (hl : FixedLabels A)
    (l : L.carrier) (m : YangMills.TestFunction) (v : A.fields.domain) (t : ℝ) :
    flow A t (A.fields.field l m v).val =
      (A.fields.field l (shiftTest A t m) ⟨flow A t v.val, flow_mem hw t v⟩).val := by
  have h := hw.fieldCovariance (A.poincare.pureTranslation (along t)) l m v
  rw [hl (along t) l] at h
  simp only [flow, ← A.translationCompatibility]
  exact h

theorem field_deriv (A : WightmanTheory H L) (hw : A.Axioms) (hl : FixedLabels A)
    (l : L.carrier) (m dm : YangMills.TestFunction)
    (hcont : ContinuousAt (fun t => shiftTest A t m) 0)
    (hs : Tendsto (fun t : ℝ => ((t⁻¹:ℝ):ℂ) • (shiftTest A t m - m)) (𝓝[≠] 0) (𝓝 dm))
    (v dv : A.fields.domain) (hv : HasDerivAt (fun t => flow A t v.val) dv.val 0) :
    HasDerivAt (fun t => flow A t (A.fields.field l m v).val)
      ((A.fields.field l dm v).val + (A.fields.field l m dv).val) 0 := by
  apply weak_to_strong A hw
  intro y
  have ht : Tendsto (fun t => shiftTest A t m) (𝓝[≠] 0) (𝓝 m) := by
    simpa only [shiftTest_zero] using hcont.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  have had := ((hw.w1.domain.tempered (A.adjointLabel l) y).tendsto _).comp
    ((conjugateTest.continuous.tendsto m).comp ht)
  have hm := ((hw.w1.domain.tempered l v).tendsto _).comp hs
  have h1 := (tendsto_const_nhds (x := y.val)).inner (𝕜 := ℂ) hm
  have h2 := had.inner (𝕜 := ℂ) hv.tendsto_slope_zero
  rw [hasDerivAt_iff_tendsto_slope_zero, inner_add_right, adjoint_right hw.w1 l m]
  refine (h1.add h2).congr' ?_
  filter_upwards with t
  simp only [Function.comp_apply, zero_add, flow_zero, flow_covariance A hw.w2 hl l m v t,
    map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Submodule.coe_smul_of_tower,
    Submodule.coe_sub, inner_smul_right, inner_sub_right, Complex.real_smul]
  let vt : A.fields.domain := ⟨flow A t v.val, flow_mem hw.w2 t v⟩
  have e := adjoint_right hw.w1 l (shiftTest A t m) y vt
  have e' := adjoint_right hw.w1 l (shiftTest A t m) y v
  dsimp only [vt] at e
  rw [e, e', inner_smul_right_eq_smul, Complex.real_smul, inner_sub_right]
  ring

end StressGap
