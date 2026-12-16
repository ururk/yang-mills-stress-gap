import StressGap
import CountBoost

/-! Spectral invariance and spatial differences of the smeared energy vector. -/
noncomputable section
namespace Count
open YangMills MeasureTheory Filter StressGap WilsonPair
open scoped Topology InnerProductSpace

variable {H : HilbertSpace} {L : FieldLabels} {A : WightmanTheory H L}

theorem projection_move (ha : A.W0) (d : ℝ) (x : Spacetime) (v : H.carrier) :
    low A d (A.translations.operator x v) = A.translations.operator x (low A d v) := by
  have hn (w : H.carrier) : ‖low A d (A.translations.operator x w)‖ = ‖low A d w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    unfold low
    rw [← projection_mass _ (Spectral.band_meas d), ← projection_mass _ (Spectral.band_meas d),
      translated_diagonal ha]
  have hi := DFunLike.congr_fun (A.energyMomentum.intersection
    (Spectral.band_meas d) (Spectral.band_meas d)) v
  rw [Set.inter_self, ContinuousLinearMap.comp_apply] at hi
  change low A d (low A d v) = low A d v at hi
  have hz := hn (v-low A d v)
  rw [map_sub, map_sub, map_sub, hi, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at hz
  rw [hz]
  let w := A.translations.operator x (low A d v)
  have hm : ‖low A d w‖ = ‖w‖ := by
    unfold w
    rw [hn,hi,A.translations.unitary]
  have hinner : ⟪low A d w,w⟫_ℂ = ⟪low A d w,low A d w⟫_ℂ := by
    have he := DFunLike.congr_fun (A.energyMomentum.intersection
      (Spectral.band_meas d) (Spectral.band_meas d)) w
    rw [Set.inter_self, ContinuousLinearMap.comp_apply] at he
    rw [← low_inner A d (low A d w) w]
    exact congrArg (fun u => ⟪u,w⟫_ℂ) he.symm
  change low A d w = w
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜:=ℂ), hinner,inner_self_eq_norm_sq,hm]
  ring

theorem static_null (ha : A.W0) (d : ℝ) (v : H.carrier)
    (h : ∀ t : ℝ, A.translations.operator (along t) (low A d v) = low A d v) :
    low A d v = 0 := by
  have hc (t : ℝ) : charFun (A.energyMomentum.diagonal (low A d v)) (along t) =
      charFun (A.energyMomentum.diagonal (low A d v)) 0 := by
    rw [ha.spectralRepresentation, ha.spectralRepresentation, h,
      A.translations.identity, ContinuousLinearMap.id_apply]
  have hz := (Spectral.proj_iff (November.energy A.energyMomentum) (low A d v)
    (Spectral.band_meas d)).mpr (no_time hc d)
  have hi := DFunLike.congr_fun (A.energyMomentum.intersection
    (Spectral.band_meas d) (Spectral.band_meas d)) v
  rw [Set.inter_self, ContinuousLinearMap.comp_apply] at hi
  exact hi.symm.trans hz

def step (A : WightmanTheory H L) (x : Spacetime) : H.Operator :=
  A.translations.operator x - ContinuousLinearMap.id ℂ _

theorem step_average (A : WightmanTheory H L) (x : Spacetime)
    (σ : Measure Spacetime) [IsProbabilityMeasure σ] (v : H.carrier) :
    averaged A σ (step A x v) = step A x (averaged A σ v) := by
  have hi : Integrable (fun y => A.translations.operator y v) σ :=
    (integrable_const ‖v‖).mono' (A.translations.stronglyContinuous v).aestronglyMeasurable
      (ae_of_all _ (fun y => (A.translations.unitary y v).le))
  rw [averaged, averaged, ← ContinuousLinearMap.integral_comp_comm _ hi]
  apply integral_congr_ae
  filter_upwards with y
  simp only [step,sub_apply,ContinuousLinearMap.id_apply,map_sub]
  rw [← ContinuousLinearMap.comp_apply, A.translations.add, add_comm,
    ← A.translations.add,ContinuousLinearMap.comp_apply]

theorem recover (ha : A.W0) {r : ℝ} (hr : 0 < r) (d : ℝ) (v : H.carrier)
    (h : low A d (step A (EuclideanSpace.single (0:Axis) r) v) = 0) : low A d v = 0 := by
  apply static_null ha d v
  apply spatial_static A hr
  change low A d (A.translations.operator (EuclideanSpace.single (0:Axis) r) v - v) = 0 at h
  rw [map_sub, projection_move ha, sub_eq_zero] at h
  exact h

theorem recover_iff (ha : A.W0) {r : ℝ} (hr : 0 < r) (d : ℝ) (v : H.carrier) :
    low A d (step A (EuclideanSpace.single (0:Axis) r) v) = 0 ↔ low A d v = 0 := by
  refine ⟨recover ha hr d v, fun h => ?_⟩
  change low A d (A.translations.operator (EuclideanSpace.single (0:Axis) r) v - v) = 0
  rw [map_sub, projection_move ha, h, map_zero, sub_self]

end Count
