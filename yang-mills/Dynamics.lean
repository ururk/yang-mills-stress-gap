import November

/-!
A spectral consequence of vanishing time derivatives on compactly generated
states. This version avoids differentiating a projected state, or assuming
that the projection preserves the common field domain.
-/
noncomputable section
namespace StressGap
open YangMills MeasureTheory Set

def along (t : ℝ) : Spacetime := EuclideanSpace.single timeAxis t

lemma along_zero : along 0 = 0 := by simp [along]

lemma no_time {μ : Measure Spacetime} [IsFiniteMeasure μ]
    (hc : ∀ t : ℝ, charFun μ (along t) = charFun μ 0) (d : ℝ) :
    μ (Spectral.band d) = 0 := by
  have hm : Measurable YangMills.time := Spectral.ct.measurable
  have hd : μ.map YangMills.time = μ.map (fun _ => (0:ℝ)) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply_real, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
    have h := hc t
    simp only [along, charFun_apply, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
      inner_zero_right] at h
    simpa [YangMills.time] using h
  change μ (YangMills.time ⁻¹' Ioo 0 d) = 0
  rw [← Measure.map_apply hm measurableSet_Ioo, hd,
    Measure.map_apply measurable_const measurableSet_Ioo]
  simp

variable {H : YangMills.HilbertSpace} {L : FieldLabels}

def low (T : WightmanTheory H L) (d : ℝ) : H.Operator :=
  T.energyMomentum.projection (Spectral.band d)

theorem low_inner (T : WightmanTheory H L) (d : ℝ) (v w : H.carrier) :
    inner ℂ (low T d v) w = inner ℂ v (low T d w) := by
  have h := ContinuousLinearMap.adjoint_inner_left (low T d) w v
  unfold low at *
  rw [T.energyMomentum.selfAdjoint (Spectral.band_meas d)] at h
  exact h

theorem low_zero_of_static (T : WightmanTheory H L) (h : T.W0) {d : ℝ}
    (eq : ∀ t : ℝ, ∀ v : H.carrier,
      low T d (T.translations.operator (along t) v) = low T d v) :
    low T d = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have hc (t : ℝ) :
      charFun (T.energyMomentum.diagonal (low T d v)) (along t) =
      charFun (T.energyMomentum.diagonal (low T d v)) 0 := by
    rw [h.spectralRepresentation, h.spectralRepresentation, T.translations.identity,
      ContinuousLinearMap.id_apply, low_inner, eq, low_inner]
  have hz := (Spectral.proj_iff (November.energy T.energyMomentum) (low T d v)
    (Spectral.band_meas d)).mpr (no_time hc d)
  have hi := DFunLike.congr_fun (T.energyMomentum.intersection
    (Spectral.band_meas d) (Spectral.band_meas d)) v
  rw [inter_self, ContinuousLinearMap.comp_apply] at hi
  exact hi.symm.trans hz

abbrev Word (L : FieldLabels) := List (L.carrier × YangMills.TestFunction)

def Local (w : Word L) : Prop := ∀ l ∈ w, HasCompactSupport ⇑l.2

def Total (T : WightmanTheory H L) : Prop :=
  ∀ P : H.Operator, P ≠ 0 → ∃ w : Word L, Local w ∧ P (T.fields.vector w).1 ≠ 0

def orbit (T : WightmanTheory H L) (ψ : H.carrier) (w : Word L) (t : ℝ) : ℂ :=
  inner ℂ ψ (T.translations.operator (along t) (T.fields.vector w).1)

/-- Constancy is needed on translated local probes, with no norm bound on
the other matrix elements of the field product. -/
theorem low_zero (T : WightmanTheory H L) (h : T.W0) (ht : Total T) {d : ℝ}
    (hd : ∀ (ψ : H.carrier) (w : Word L), Local w → ∀ t : ℝ,
      HasDerivAt (orbit T (low T d ψ) w) 0 t) : low T d = 0 := by
  apply low_zero_of_static T h
  intro t v
  let Q := (low T d).comp (T.translations.operator (along t)) - low T d
  suffices hQ : Q = 0 from sub_eq_zero.mp (DFunLike.congr_fun hQ v)
  by_contra hn
  obtain ⟨w, hw, hne⟩ := ht Q hn
  apply hne
  change low T d (T.translations.operator (along t) (T.fields.vector w).1) -
    low T d (T.fields.vector w).1 = 0
  apply sub_eq_zero.mpr
  apply ext_inner_left ℂ
  intro u
  have hz := hd u w hw
  have e := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
    (fun t => (hz t).deriv) t 0
  unfold orbit at e
  rw [along_zero, T.translations.identity, ContinuousLinearMap.id_apply, low_inner, low_inner] at e
  exact e

end StressGap
