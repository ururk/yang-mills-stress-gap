import MirrorBase

/-! Scalar inequalities for a positive real reflection form on a compact space. -/
noncomputable section
namespace Mirror
open MeasureTheory

theorem reflection_bound (A B C : ℝ) (hp : ∀ t : ℝ, 0 ≤ A + 2*t*B + t^2*C) :
    B^2 ≤ A*C := by
  have h := discrim_le_zero (a:=C) (b:=2*B) (c:=A) fun x => by
    linarith only [hp x]
  unfold discrim at h
  linarith only [h]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {W : X → ℝ} {θ : X → X}
    {r : X → X → Prop} {A F G H : X → ℝ}

omit [CompactSpace X] [BorelSpace X] in
theorem unit_cont (μ : Measure X) (W : X → ℝ) (θ : X → X)
    (ha : Continuous A) (s : ℝ) : Continuous (unitVec μ W θ A s) := by
  unfold unitVec
  fun_prop

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] in
theorem unit_local (μ : Measure X) (W : X → ℝ) (θ : X → X)
    (ha : Local r A) (s : ℝ) : Local r (unitVec μ W θ A s) := by
  intro x y h
  rw [unitVec, unitVec, ha x y h]

omit [CompactSpace X] [BorelSpace X] in
theorem center_cont (μ : Measure X) (W : X → ℝ) (θ : X → X)
    (ha : Continuous A) (hf : Continuous F) (s : ℝ) : Continuous (centered μ W θ A s F) :=
  (hf.sub continuous_const).mul (unit_cont μ W θ ha s)

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] in
theorem center_local (μ : Measure X) (W : X → ℝ) (θ : X → X)
    (ha : Local r A) (hf : Local r F) (s : ℝ) : Local r (centered μ W θ A s F) := by
  intro x y h
  rw [centered, centered, hf x y h, unit_local μ W θ ha s x y h]

theorem form_sub_mul (hp : RP μ W θ r) (hw : Continuous W)
    (hf : Continuous F) (hg : Continuous G) (hh : Continuous H) (t : ℝ) :
    form μ W θ (fun x => F x - t * G x) H =
      form μ W θ F H - t * form μ W θ G H := by
  have h (f : X → ℝ) (hc : Continuous f) :
      Integrable (fun x => W x * (f x * H (θ x))) μ :=
    (hw.mul (hc.mul (hh.comp hp.cont))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold form
  rw [← integral_const_mul, ← integral_sub (h F hf) ((h G hg).const_mul t)]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem form_sub (hp : RP μ W θ r) (hw : Continuous W)
    (hf : Continuous F) (hg : Continuous G) (hh : Continuous H) :
    form μ W θ (F - G) H = form μ W θ F H - form μ W θ G H := by
  simpa only [one_mul] using! form_sub_mul hp hw hf hg hh 1

theorem form_difference (hp : RP μ W θ r) (hw : Continuous W)
    (hf : Continuous F) (hl : Local r F) (hg : Continuous G) (hk : Local r G) (t : ℝ) :
    form μ W θ (fun x => F x - t * G x) (fun x => F x - t * G x) =
      form μ W θ F F - 2*t*form μ W θ F G + t^2*form μ W θ G G := by
  have hc : Continuous (fun x => F x - t * G x) := hf.sub (continuous_const.mul hg)
  have hd : Local r (fun x => F x - t * G x) := fun x y h => by simp only [hl x y h,hk x y h]
  rw [form_sub_mul hp hw hf hg hc, hp.symm hf hc hl hd, hp.symm hg hc hk hd,
    form_sub_mul hp hw hf hg hf, form_sub_mul hp hw hf hg hg, hp.symm hg hf hk hl]
  ring

theorem form_cs (hp : RP μ W θ r) (hw : Continuous W)
    (hf : Continuous F) (hl : Local r F) (hg : Continuous G) (hk : Local r G) :
    (form μ W θ F G)^2 ≤ form μ W θ F F * form μ W θ G G := by
  apply reflection_bound
  intro t
  have hc : Continuous (fun x => F x - -t * G x) := hf.sub (continuous_const.mul hg)
  have hd : Local r (fun x => F x - -t * G x) := fun x y h => by simp only [hl x y h,hk x y h]
  have h := hp.pos hc hd
  rw [form_difference hp hw hf hl hg hk] at h
  linarith only [h]

theorem form_twice (hp : RP μ W θ r) (hw : Continuous W)
    (hf : Continuous F) (hl : Local r F) (hg : Continuous G) (hk : Local r G) :
    2 * form μ W θ F G ≤ form μ W θ F F + form μ W θ G G := by
  have hd : Local r (F - G) := fun x y h => by simp only [Pi.sub_apply, hl x y h,hk x y h]
  have h := hp.pos (hf.sub hg) hd
  have he : form μ W θ (F-G) (F-G) = form μ W θ F F -
      2*form μ W θ F G + form μ W θ G G := by
    simpa using! form_difference hp hw hf hl hg hk 1
  linarith only [h,he]

end Mirror
