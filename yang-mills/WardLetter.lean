import Dynamics

/-! # Time translation of one field by a localized charge

Specialize the continued Ward law to constant Lorentz coordinates and unit
time velocity. Its label derivative vanishes by injectivity within each grade.
-/
noncomputable section
namespace StressGap
open YangMills YangMills.Reconstruction Set MeasureTheory
open scoped Matrix.Norms.Frobenius

variable {H : HilbertSpace} {L : FieldLabels}

def shiftTest (T : WightmanTheory H L) (t : ℝ) (f : YangMills.TestFunction) :
    YangMills.TestFunction :=
  T.poincare.onTests (T.poincare.pureTranslation (along t)) f

theorem shiftTest_apply (T : WightmanTheory H L) (t : ℝ) (f : YangMills.TestFunction)
    (x : Spacetime) : shiftTest T t f x = f (x - along t) := by
  obtain ⟨h₁, h₂⟩ := T.poincare.translationCoordinates (along t)
  rw [shiftTest, T.poincare.pullback, h₁, h₂, inv_one]
  rfl

theorem shiftTest_zero (T : WightmanTheory H L) (f : YangMills.TestFunction) :
    shiftTest T 0 f = f := by
  ext1 x
  rw [shiftTest_apply, along_zero, sub_zero]

/-- A localized time-translation charge test, relative to a compact set
containing the supports of the fields to which the Ward law will be applied. -/
structure Window (X : Set Spacetime) (q : YangMills.TestFunction) : Prop where
  compact : IsCompact X
  data : ∃ f : SchwartzMap ℝ ℂ, HasCompactSupport ⇑f ∧
    (∀ τ, ((f τ).re : ℂ) = f τ) ∧ (∫ τ, f τ) = 1 ∧
    ∃ c : SchwartzMap Space ℂ, HasCompactSupport ⇑c ∧
      (∃ o : Space, ∃ R : ℝ, 0 < R ∧ EqOn ⇑c (fun _ => 1) (Metric.ball o R) ∧
        ∀ x : Spacetime, YangMills.time x ∈ tsupport f → spatial x ∉ Metric.ball o R →
          ∀ z ∈ X, x - z ∈ spacelike) ∧
      ∀ x, q x = c (spatial x) * f (YangMills.time x)

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem stress_time_time (T : Hierarchy C) :
    minkowskiStress T timeAxis timeAxis = T.toLabel 4 (T.stress timeAxis timeAxis) := by
  simp [minkowskiStress, wickAxis, Complex.I_mul_I]

private lemma velocity_time (x : Spacetime) :
    affineVelocity (along 1) 0 x timeAxis = 1 := by
  simp [affineVelocity, along]

private lemma velocity_space {a : Axis} (ha : a ≠ timeAxis) (x : Spacetime) :
    affineVelocity (along 1) 0 x a = 0 := by
  simp [affineVelocity, along, ha]

theorem ward_letter (h : T.Reconstructed) {A : WightmanTheory H T.labels}
    (W : ContinuedStress T A)
    {X : Set Spacetime} {q : YangMills.TestFunction} (hw : Window X q)
    (l : T.labels.carrier) (m : YangMills.TestFunction) (hm : tsupport m ⊆ X) :
    ∃ dm : YangMills.TestFunction, (∀ x, dm x = -Maxwell.partialD timeAxis (fun y => m y) x) ∧
      let Q := A.fields.field (T.toLabel 4 (T.stress timeAxis timeAxis)) q
      let B := A.fields.field l m
      Complex.I • (Q.comp B - B.comp Q) = A.fields.field l dm := by
  obtain ⟨⟨d, b⟩, hb⟩ := h.covers l
  change T.toLabel d b = l at hb
  subst l
  let p := (A.poincare.coordinates 1).1
  obtain ⟨u, du, hu, hdu, law⟩ := W.implements d b (fun _ => p)
    A.poincare.identityCoordinates.1 0 (hasDerivAt_const _ _) (along 1)
  have hconst : u = fun _ => u 0 := by
    funext t
    exact h.injective d ((hu t).trans (hu 0).symm)
  have hzero : du = 0 := by
    rw [hconst] at hdu
    exact hdu.unique (hasDerivAt_const _ _)
  obtain ⟨f, hf, hr, hn, c, hc, ho, hq⟩ := hw.data
  obtain ⟨J, D, hJ, hD, he⟩ := law X hw.compact f hf hr hn c hc ho m hm
  have hJt : J timeAxis = q := by
    ext1 x
    rw [hJ, velocity_time, Complex.ofReal_one, one_mul, hq]
  have hJs (a : Axis) (ha : a ≠ timeAxis) : J a = 0 := by
    ext1 x
    simp [hJ, velocity_space ha]
  have hDs (a : Axis) (ha : a ≠ timeAxis) : D a = 0 := by
    ext1 x
    simp [hD, velocity_space ha, Maxwell.partialD]
  refine ⟨D timeAxis, ?_, ?_⟩
  · intro x
    simp only [hD, velocity_time, Complex.ofReal_one, one_mul]
  · dsimp only at he ⊢
    rw [Finset.sum_eq_single_of_mem timeAxis (Finset.mem_univ _)
        (fun a _ ha => by rw [hJs a ha, map_zero]),
      Finset.sum_eq_single_of_mem timeAxis (Finset.mem_univ _)
        (fun a _ ha => by rw [hDs a ha, map_zero]),
      hJt, stress_time_time, hzero, map_zero, map_zero, LinearMap.zero_apply, zero_add] at he
    exact he

end StressGap
