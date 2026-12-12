import Exclusion
import FieldTransfer
import FiniteApprox
import SpectralAverage

/-! A Fourier exclusion on a spectral subspace extends from a fixed
right vector to a continuous moving vector by finite-rank approximation. -/

noncomputable section
namespace StressGap
open YangMills MeasureTheory
open scoped ComplexConjugate
variable {H : HilbertSpace} {L : FieldLabels}

lemma spectral_left (A : WightmanTheory H L) (h : A.W0) (φ : ℝ × Space → ℂ)
    (hi : Integrable φ) (ψ v : H.carrier)
    (hz : ∀ᵐ p ∂A.energyMomentum.diagonal ψ, (∫ y, φ y * phase p y) = 0) :
    (∫ y, φ y * inner ℂ ψ (A.translations.operator (join y) v)) = 0 := by
  have hc : Integrable (fun y => conj (φ y)) :=
    hi.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
      (ae_of_all _ fun y => (RCLike.norm_conj _).le)
  have hs := spectral_zero A h _ continuous_join.neg _ hc ψ (by
    filter_upwards [hz] with p hp
    have he (y : ℝ × Space) :
        conj (φ y) * Complex.exp (↑(inner ℝ p (-join y)) * Complex.I) =
          conj (φ y * phase p y) := by
      simp [phase, ← Complex.exp_conj]
    simp only [Pi.neg_apply, he, integral_conj, hp, map_zero])
  have ho := orbit_integrable A _ continuous_join.neg _ hc ψ
  have he := (innerSL ℂ v).integral_comp_comm ho
  rw [hs, map_zero] at he
  have eq := congrArg (starRingEnd ℂ) he
  rw [← integral_conj] at eq
  simpa only [innerSL_apply_apply, inner_smul_right, map_mul, starRingEnd_self_apply,
    inner_conj_symm, Pi.neg_apply, map_zero, tr_flip A (join _)] using eq

theorem spectral_lift (A : WightmanTheory H L) (h : A.W0) (φ : ℝ × Space → ℂ)
    {Y : ℝ × Space → H.carrier} (hy : Continuous Y) (hi : Integrable (fun y => φ y • Y y))
    (ψ : H.carrier)
    (hz : ∀ᵐ p ∂A.energyMomentum.diagonal ψ, (∫ y, (φ y * phase p y) • Y y) = 0) :
    (∫ y, φ y * inner ℂ ψ (A.translations.operator (join y) (Y y))) = 0 := by
  let U (y : ℝ × Space) := (innerSL ℂ ψ).comp (A.translations.operator (join y))
  have hu (v : H.carrier) : Continuous (fun y => U y v) :=
    (innerSL ℂ ψ).continuous.comp ((A.translations.stronglyContinuous v).comp continuous_join)
  have hb : ∃ C : ℝ, ∀ y, ‖U y‖ ≤ C := by
    refine ⟨‖ψ‖, fun y => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_⟩
    simpa only [U, ContinuousLinearMap.comp_apply, innerSL_apply_apply, A.translations.unitary] using
      (norm_inner_le_norm (𝕜 := ℂ) ψ (A.translations.operator (join y) v))
  refine finite_lift hy φ hi U hu hb ?_
  intro e v
  have hi' : Integrable (fun y => φ y * inner ℂ e (Y y)) := by
    simpa only [inner_smul_right] using hi.const_inner (𝕜 := ℂ) e
  apply spectral_left A h _ hi' ψ v
  filter_upwards [hz] with p hp
  have hm : Integrable (fun y => (φ y * phase p y) • Y y) := by
    simp_rw [mul_comm (φ _) (phase _ _), mul_smul]
    exact hi.norm.mono' ((phase_cont p).aestronglyMeasurable.smul hi.aestronglyMeasurable)
      (ae_of_all _ fun y => by rw [norm_smul, phase_norm, one_mul])
  have he := (innerSL ℂ e).integral_comp_comm hm
  rw [hp, map_zero] at he
  simp only [innerSL_apply_apply, inner_smul_right] at he
  refine Eq.trans (integral_congr_ae (ae_of_all _ (fun y => ?_))) he
  ring

end StressGap
