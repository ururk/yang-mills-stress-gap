import JointKernel
import ProductWard

/-! Translation covariance and transfer of an integrated zero through
unbounded field products using their common invariant domain. -/
noncomputable section
namespace StressGap
open YangMills MeasureTheory Filter
open scoped Topology

variable {H : HilbertSpace} {L : FieldLabels}

lemma tr_cancel (A : WightmanTheory H L) (x : Spacetime) (v : H.carrier) :
    A.translations.operator x (A.translations.operator (-x) v) = v := by
  rw [← ContinuousLinearMap.comp_apply, A.translations.add, add_neg_cancel, A.translations.identity]
  rfl

lemma tr_flip (A : WightmanTheory H L) (x : Spacetime) (v w : H.carrier) :
    inner ℂ v (A.translations.operator x w) = inner ℂ (A.translations.operator (-x) v) w := by
  have h := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (A.translations.operator x)).mp
    (A.translations.unitary _) (A.translations.operator (-x) v) w
  rwa [tr_cancel] at h

lemma tr_cont (A : WightmanTheory H L) {X : ℝ × Space → Spacetime}
    (hx : Continuous X) {Y : ℝ × Space → H.carrier} (hy : Continuous Y) :
    Continuous (fun y => A.translations.operator (X y) (Y y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  have ht := ((A.translations.stronglyContinuous (Y y)).comp hx).tendsto y
  have hz : Tendsto (fun z => A.translations.operator (X z) (Y z - Y y)) (𝓝 y) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [A.translations.unitary]
    simpa using ((hy.tendsto y).sub (tendsto_const_nhds (x := Y y))).norm
  unfold ContinuousAt
  simpa only [map_sub, Function.comp_apply, sub_add_cancel, zero_add] using hz.add ht

def moved (A : WightmanTheory H L) (h : A.W2) (x : Spacetime) (v : A.fields.domain) :
    A.fields.domain :=
  ⟨A.translations.operator x v.val, by rw [← A.translationCompatibility]; exact h.domainInvariant _ v.2⟩

lemma field_moved (A : WightmanTheory H L) (h : A.W2) (hl : FixedLabels A)
    (x : Spacetime) (l : L.carrier) (f : YangMills.TestFunction) (v : A.fields.domain) :
    (A.fields.field l (SchwartzMap.compSubConstCLM ℂ x f) v).val =
      A.translations.operator x (A.fields.field l f (moved A h (-x) v)).val := by
  have he := h.fieldCovariance (A.poincare.pureTranslation x) l f (moved A h (-x) v)
  rw [hl, translate_onTests] at he
  rw [← A.translationCompatibility, he]
  congr 2
  apply Subtype.ext
  symm
  change A.poincare.onStates (A.poincare.pureTranslation x) (A.translations.operator (-x) v.val) = v.val
  rw [A.translationCompatibility, tr_cancel]

lemma field_vacuum (A : WightmanTheory H L) (h : A.W2) (hl : FixedLabels A)
    (x : Spacetime) (l : L.carrier) (f : YangMills.TestFunction) :
    (A.fields.field l (SchwartzMap.compSubConstCLM ℂ x f) A.fields.vacuum).val =
      A.translations.operator x (A.fields.field l f A.fields.vacuum).val := by
  rw [field_moved A h hl, show moved A h (-x) A.fields.vacuum = A.fields.vacuum by
    apply Subtype.ext
    change A.translations.operator _ _ = _
    rw [← A.translationCompatibility]
    exact h.vacuumInvariant _]

lemma prefix_adjoint (A : WightmanTheory H L) (h : A.W1) (w : Word L) (v : A.fields.domain) :
    ∃ u : A.fields.domain, ∀ x : A.fields.domain,
      inner ℂ v.val (prefixMap A w x).val = inner ℂ u.val x.val := by
  induction w generalizing v with
  | nil => exact ⟨v, fun _ => rfl⟩
  | cons a w ih =>
    obtain ⟨u, hu⟩ := ih (A.fields.field (A.adjointLabel a.1) (conjugateTest a.2) v)
    refine ⟨u, fun x => ?_⟩
    rw [prefixMap, LinearMap.comp_apply, adjoint_right h, hu]

/-- No bounded extension of the word or invariance of the domain under
spectral projections is needed. -/
lemma field_integral_zero (A : WightmanTheory H L) (h : A.W1)
    (w : Word L) (Y : ℝ × Space → A.fields.domain) (φ : ℝ × Space → ℂ)
    (i : Integrable (fun y => φ y • (Y y).val))
    (j : Integrable (fun y => φ y • (prefixMap A w (Y y)).val))
    (hz : (∫ y, φ y • (Y y).val) = 0) :
    (∫ y, φ y • (prefixMap A w (Y y)).val) = 0 := by
  apply ext_inner_left ℂ
  intro v
  apply closure_minimal _ (isClosed_eq (continuous_id.inner (𝕜 := ℂ) continuous_const)
    (continuous_id.inner continuous_const)) (h.domain.denseDomain v)
  intro u hu
  obtain ⟨z,hz'⟩ := prefix_adjoint A h w ⟨u,hu⟩
  have he := (innerSL ℂ z.val).integral_comp_comm i
  rw [hz, map_zero] at he
  have hd := (innerSL ℂ u).integral_comp_comm j
  simp only [map_smul, innerSL_apply_apply] at he hd
  change ∀ x : A.fields.domain, inner ℂ u (prefixMap A w x).val = _ at hz'
  simp_rw [hz'] at hd
  exact hd.symm.trans (he.trans (inner_zero_right _).symm)

end StressGap
