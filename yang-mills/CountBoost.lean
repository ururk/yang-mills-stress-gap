import CountBoostMap

/-! A vector with a spatial period has constant time evolution.
Conjugating long translations by small boosts keeps a finite
time displacement in the limit. -/
noncomputable section
namespace Count
open YangMills Filter
open scoped Topology

variable {H : HilbertSpace} {L : FieldLabels} (A : WightmanTheory H L)

private def motion (s : ℝ) : A.poincare.Symmetry :=
  A.poincare.coordinates.symm (boost s,0)

private theorem motion_start : motion A 0 = 1 := by
  apply A.poincare.coordinates.injective
  rw [motion,Homeomorph.apply_symm_apply]
  exact Prod.ext (Subtype.ext (boost_start.trans A.poincare.identityCoordinates.1.symm))
    A.poincare.identityCoordinates.2.symm

private theorem intertwine (s : ℝ) (x : Spacetime) (v : H.carrier) :
    A.translations.operator ((boost s).val.val x) (A.poincare.onStates (motion A s) v) =
      A.poincare.onStates (motion A s) (A.translations.operator x v) := by
  have hu : A.poincare.coordinates (motion A s) = (boost s,0) :=
    A.poincare.coordinates.apply_symm_apply _
  have he : A.poincare.pureTranslation ((boost s).val.val x) * motion A s =
      motion A s * A.poincare.pureTranslation x := by
    apply A.poincare.coordinates.injective
    apply Prod.ext
    · apply Subtype.ext
      rw [(A.poincare.productCoordinates _ _).1,(A.poincare.productCoordinates _ _).1,
        (A.poincare.translationCoordinates _).1,(A.poincare.translationCoordinates _).1,
        one_mul,mul_one]
    rw [(A.poincare.productCoordinates _ _).2,(A.poincare.productCoordinates _ _).2,hu,
      (A.poincare.translationCoordinates _).2,(A.poincare.translationCoordinates _).2]
    simp
  rw [← A.translationCompatibility,← A.translationCompatibility,
    ← ContinuousLinearMap.comp_apply,← A.poincare.composition,he,A.poincare.composition,
    ContinuousLinearMap.comp_apply]

private theorem deviation (s : ℝ) (x : Spacetime) {v : H.carrier}
    (hv : A.translations.operator x v = v) :
    ‖A.translations.operator ((boost s).val.val x - x) v - v‖ ≤
      2 * ‖A.poincare.onStates (motion A s) v - v‖ := by
  let y := (boost s).val.val x
  let w := A.poincare.onStates (motion A s) v
  have he : A.translations.operator (y-x) v = A.translations.operator y v := by
    have h := DFunLike.congr_fun (A.translations.add (y-x) x) v
    rwa [ContinuousLinearMap.comp_apply,hv,sub_add_cancel] at h
  have hw : A.translations.operator y w = w := (intertwine A s x v).trans (by rw [hv])
  rw [he,two_mul]
  have hd := dist_triangle (A.translations.operator y v) w v
  simp only [dist_eq_norm] at hd
  refine hd.trans ?_
  have hnorm : ‖A.translations.operator y v - w‖ = ‖w-v‖ := by
    conv_lhs => rw [← hw,← map_sub,A.translations.unitary,norm_sub_rev]
  rw [hnorm]

private theorem displacement {r : ℝ} (hr : 0 < r) (t : ℝ) :
    let s := fun n : ℕ => t / ((n:ℝ)*r)
    let x := fun n : ℕ => (EuclideanSpace.single (0:Axis) ((n:ℝ)*r) : Spacetime)
    Tendsto s atTop (𝓝 0) ∧ Tendsto (fun n => (boost (s n)).val.val (x n) - x n)
      atTop (𝓝 (EuclideanSpace.single timeAxis t)) := by
  intro s x
  have hs : Tendsto s atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hr)
  refine ⟨hs,?_⟩
  have hγ : Continuous gamma := by unfold gamma; fun_prop
  have h0 : Tendsto (fun n => t * s n / (gamma (s n) + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using!
      (hs.const_mul t).div (((hγ.tendsto 0).comp hs).add_const 1) (by have := gamma_pos 0; positivity)
  have hv := (h0.smul_const (EuclideanSpace.single (0:Axis) (1:ℝ) : Spacetime)).add_const
    (EuclideanSpace.single timeAxis t)
  rw [zero_smul,zero_add] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs' : s n * ((n:ℝ)*r) = t := div_mul_cancel₀ t (by positivity)
  have hc : t * s n / (gamma (s n)+1) = (n:ℝ)*r*(gamma (s n)-1) := by
    apply (div_eq_iff (by have := gamma_pos (s n); positivity : gamma (s n)+1 ≠ 0)).mpr
    linear_combination -(s n) * hs' - ((n:ℝ)*r) * gamma_sq (s n)
  dsimp only [x]
  rw [plane_delta,hs',hc]

theorem spatial_static {r : ℝ} (hr : 0 < r) {v : H.carrier}
    (hv : A.translations.operator (EuclideanSpace.single (0:Axis) r) v = v) (t : ℝ) :
    A.translations.operator (EuclideanSpace.single timeAxis t) v = v := by
  let s := fun n : ℕ => t / ((n:ℝ)*r)
  let x := fun n : ℕ => (EuclideanSpace.single (0:Axis) ((n:ℝ)*r) : Spacetime)
  have hn (n : ℕ) : A.translations.operator (x n) v = v := by
    induction n with
    | zero =>
      have hx : x 0 = 0 := by
        ext i
        by_cases hi : i = 0
        · subst i; simp [x]
        simp [x,hi]
      rw [hx,A.translations.identity,ContinuousLinearMap.id_apply]
    | succ n ih =>
      have hx : x (n+1) = x n + EuclideanSpace.single 0 r := by
        ext i
        by_cases hi : i = 0
        · subst i; simp [x,add_mul]
        simp [x,hi]
      rw [hx,← A.translations.add,ContinuousLinearMap.comp_apply,hv,ih]
  obtain ⟨hs,hx⟩ := displacement hr t
  have hcont : Continuous (fun a => A.poincare.onStates (motion A a) v) :=
    (A.poincare.stronglyContinuous v).comp (A.poincare.coordinates.symm.continuous.comp
      (boost_cont.prodMk continuous_const))
  have hw := (hcont.tendsto 0).comp hs
  have h1 := ((((A.translations.stronglyContinuous v).tendsto _).comp hx).sub_const v).norm
  have h2 := ((hw.sub_const v).norm).const_mul 2
  have hu := le_of_tendsto_of_tendsto h1 h2
    (Eventually.of_forall fun n => deviation A (s n) (x n) (hn n))
  simpa only [motion_start,A.poincare.identity,ContinuousLinearMap.id_apply,sub_self,norm_zero,
    mul_zero,norm_le_zero_iff,sub_eq_zero] using hu

end Count
