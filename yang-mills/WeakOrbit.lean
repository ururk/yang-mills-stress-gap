import Dynamics

/-! Weak differentiation on the invariant domain suffices. Translate the weak
identity, integrate its continuous right hand side, and use density. -/
noncomputable section
namespace StressGap
open YangMills MeasureTheory Filter
open scoped Topology

variable {H : HilbertSpace} {L : FieldLabels}

abbrev flow (A : WightmanTheory H L) (t : ℝ) := A.translations.operator (along t)

theorem flow_zero (A : WightmanTheory H L) (v : H.carrier) : flow A 0 v = v := by
  rw [flow, along_zero, A.translations.identity]
  rfl

theorem flow_add (A : WightmanTheory H L) (t u : ℝ) (v : H.carrier) :
    flow A (t+u) v = flow A t (flow A u v) := by
  have he : along (t+u) = along t + along u := by
    ext i
    simp [along, PiLp.single_apply]
    split <;> simp
  unfold flow
  rw [he, ← A.translations.add, ContinuousLinearMap.comp_apply]

lemma flow_cont (A : WightmanTheory H L) (v : H.carrier) :
    Continuous (fun t => flow A t v) := by
  apply (A.translations.stronglyContinuous v).comp
  have he : along = fun t : ℝ => t • along 1 := by
    ext t i
    simp [along, PiLp.single_apply]
  rw [he]
  fun_prop

lemma flow_mem {A : WightmanTheory H L} (h : A.W2) (t : ℝ) (y : A.fields.domain) :
    flow A t y.val ∈ A.fields.domain := by
  rw [flow, ← A.translationCompatibility]
  exact h.domainInvariant _ y.property

lemma flow_flip (A : WightmanTheory H L) (t : ℝ) (y v : H.carrier) :
    inner ℂ y (flow A t v) = inner ℂ (flow A (-t) y) v := by
  have h := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (flow A (-t))).mp
    (A.translations.unitary _) y (flow A t v)
  rw [← flow_add, neg_add_cancel, flow_zero] at h
  exact h.symm

theorem weak_to_strong (A : WightmanTheory H L) (h : A.Axioms) (v w : H.carrier)
    (weak : ∀ y : A.fields.domain, HasDerivAt (fun t => inner ℂ y.val (flow A t v))
      (inner ℂ y.val w) 0) :
    HasDerivAt (fun t => flow A t v) w 0 := by
  have hd (y : A.fields.domain) (t : ℝ) : HasDerivAt (fun s => inner ℂ y.val (flow A s v))
      (inner ℂ y.val (flow A t w)) t := by
    have hh := weak ⟨flow A (-t) y.val, flow_mem h.w2 _ y⟩
    rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
    simp only [flow_add, flow_zero, flow_flip A t, zero_add] at hh ⊢
    exact hh
  let G := fun t : ℝ => ∫ r in (0:ℝ)..t, flow A r w
  have hg (t : ℝ) : HasDerivAt G (flow A t w) t :=
    intervalIntegral.integral_hasDerivAt_right ((flow_cont A w).intervalIntegrable _ _)
      (flow_cont A w).aestronglyMeasurable.stronglyMeasurableAtFilter
      (flow_cont A w).continuousAt
  have he (t : ℝ) : flow A t v = v + G t := by
    apply ext_inner_left ℂ
    intro y
    have closed := isClosed_eq
      (continuous_id.inner (𝕜 := ℂ) (continuous_const (y := flow A t v)))
      (continuous_id.inner (𝕜 := ℂ) (continuous_const (y := v + G t)))
    apply closure_minimal _ closed (h.w1.domain.denseDomain y)
    intro z hz
    have hz' (s : ℝ) : HasDerivAt (fun u => inner ℂ z (flow A u v) - inner ℂ z (G u)) 0 s := by
      have d := (hd ⟨z,hz⟩ s).sub ((hasDerivAt_const s z).inner ℂ (hg s))
      simp at d; exact d
    have e := is_const_of_deriv_eq_zero (fun s => (hz' s).differentiableAt)
      (fun s => (hz' s).deriv) t 0
    have h0 : G 0 = 0 := by simp [G]
    change inner ℂ z (flow A t v) = inner ℂ z (v + G t)
    rw [inner_add_right]
    simp only [h0, inner_zero_right, sub_zero, flow_zero] at e
    exact sub_eq_iff_eq_add.mp e
  simp_rw [he]
  simpa only [flow_zero] using (hg 0).const_add v

end StressGap
