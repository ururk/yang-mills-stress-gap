import MirrorForm
import MirrorDeriv

/-! Use a single scalar projection on the chord to control the normalized
overlap by the length of a path. The form may have a null space. -/
noncomputable section
namespace Mirror
open MeasureTheory Seam

theorem chord {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, f 1 - f 0 = d s := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one hc.continuousOn (fun x _ => hd x)
  exact ⟨s,hs,by simpa using h.symm⟩

theorem projection {f d q : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    (hq : Continuous q) (hf : 0 ≤ f 1 - f 0)
    (hb : ∀ x ∈ Set.Ioo (0:ℝ) 1, (d x)^2 ≤ q x * (f 1 - f 0)) :
    f 1 - f 0 ≤ (∫ s in (0:ℝ)..1, Real.sqrt (q s))^2 := by
  let a := Real.sqrt (f 1 - f 0)
  let g (x : ℝ) := ∫ s in (0:ℝ)..x, Real.sqrt (q s)
  have hg (x : ℝ) : HasDerivAt g (Real.sqrt (q x)) x :=
    intervalIntegral.integral_hasDerivAt_right (hq.sqrt.intervalIntegrable _ _)
      hq.sqrt.aestronglyMeasurable.stronglyMeasurableAtFilter hq.sqrt.continuousAt
  obtain ⟨x,hx,he⟩ := chord fun t => (hd t).sub ((hg t).mul_const a)
  have hz : g 0 = 0 := by simp [g]
  have hu : d x ≤ Real.sqrt (q x) * a := by
    simpa only [Real.sqrt_mul' _ hf] using Real.le_sqrt_of_sq_le (hb x hx)
  have ha : a^2 = f 1 - f 0 := Real.sq_sqrt hf
  change f 1 - f 0 ≤ (g 1)^2
  simp only [Pi.sub_apply, hz, zero_mul] at he
  linarith only [he,hu,ha,sq_nonneg (a - g 1)]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {W : X → ℝ} {θ : X → X}
    {r : X → X → Prop} {A : X → ℝ}

theorem path_bound (hp : RP μ W θ r) (hw : Continuous W) (hw' : ∀ x, 0 < W x)
    (ha : Continuous A) (hl : Local r A) {q : ℝ → ℝ} (hq : Continuous q)
    (hb : ∀ s ∈ Set.Ioo (0:ℝ) 1, mixed μ W A (A ∘ θ) s s ≤ q s) :
    let v := unitVec μ W θ A
    form μ W θ (v 1 - v 0) (v 1 - v 0) ≤ (∫ s in (0:ℝ)..1, Real.sqrt (q s))^2 := by
  let v := unitVec μ W θ A
  let D := v 1 - v 0
  have hc := unit_cont μ W θ ha
  have hk := unit_local μ W θ hl
  have hD : Continuous D := (hc 1).sub (hc 0)
  have hL : Local r D := fun x y h => by
    simp only [D, v, Pi.sub_apply, hk 1 x y h, hk 0 x y h]
  have hpos := hp.pos hD hL
  have he : form μ W θ D D = form μ W θ (v 1) D - form μ W θ (v 0) D :=
    form_sub hp hw (hc 1) (hc 0) hD
  change form μ W θ D D ≤ _
  rw [he]
  apply projection (unitVec_deriv hp hw hw' ha hl hD) hq (he ▸ hpos)
  intro s hs
  have h := form_cs hp hw (center_cont μ W θ ha ha s) (center_local μ W θ hl hl s) hD hL
  rw [centered_norm hp hw hw' ha s] at h
  rw [← he]
  exact h.trans (mul_le_mul_of_nonneg_right (hb s hs) hpos)

end Mirror
