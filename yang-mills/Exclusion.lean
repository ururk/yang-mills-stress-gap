import JointKernel
import Dynamics
import Barrier

/-! Geometry of the two spectral terms of the translated commutator.
The energy-density vector may have an arbitrary vacuum component. -/
noncomputable section
namespace StressGap
open YangMills MeasureTheory Set
open scoped SchwartzMap ContDiff

variable {H : HilbertSpace} {L : FieldLabels}

theorem ae_cone (A : WightmanTheory H L) (ha : A.W0) (v : H.carrier) :
    ∀ᵐ p ∂A.energyMomentum.diagonal v, ‖spatial p‖ ≤ YangMills.time p := by
  have hc : MeasurableSet forwardCone := by
    have hs : Continuous spatial := (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
      (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)
    exact measurableSet_le hs.norm.measurable Spectral.ct.measurable
  exact ae_iff.mpr ((Spectral.proj_iff (November.energy A.energyMomentum) v hc.compl).mp
    (by change A.energyMomentum.projection forwardConeᶜ v = 0; rw [ha.positiveEnergy]; rfl))

theorem ae_low (A : WightmanTheory H L) (v : H.carrier) (d : ℝ) :
    ∀ᵐ p ∂A.energyMomentum.diagonal (low A d v), p ∈ Spectral.band d := by
  apply ae_iff.mpr
  apply (Spectral.proj_iff (November.energy A.energyMomentum) (low A d v)
    (Spectral.band_meas d).compl).mp
  change A.energyMomentum.projection (Spectral.band d)ᶜ (low A d v) = 0
  rw [low, ← ContinuousLinearMap.comp_apply, A.energyMomentum.intersection
    (Spectral.band_meas d).compl (Spectral.band_meas d), compl_inter_self, A.energyMomentum.empty]
  rfl

def phase (p : Spacetime) (y : ℝ × Space) :=
  Complex.exp (↑(inner ℝ p (join y)) * Complex.I)

lemma phase_norm (p : Spacetime) (y : ℝ × Space) : ‖phase p y‖ = 1 := by
  simp [phase, Complex.norm_exp]

lemma phase_cont (p : Spacetime) : Continuous (phase p) := by
  unfold phase
  exact ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_join)).mul
    continuous_const).cexp

lemma phase_sub (p q : Spacetime) (y : ℝ × Space) :
    phase p y * Complex.exp (↑(inner ℝ q (-join y)) * Complex.I) = phase (p-q) y := by
  simp only [phase, ← Complex.exp_add, inner_sub_left, inner_neg_right, Complex.ofReal_neg,
    Complex.ofReal_sub, sub_mul, neg_mul]
  rw [sub_eq_add_neg]

variable {μ a : ℝ} {f : 𝓢(ℝ, ℝ)} {g : Space → ℝ}

theorem kernel_excludes (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : ∀ k ∈ tsupport g, ∀ x ∈ tsupport (f : ℝ → ℝ), a - ‖k‖ < μ + x ∧ μ + x < 3 * μ)
    (p : Spacetime) (h : YangMills.time p + ‖spatial p‖ ≤ a ∨ 3 * μ ≤ YangMills.time p) :
    (∫ y, kernelTest μ f g y * phase p y) = 0 := by
  apply kernel_zero μ f hg hc
  by_contra! hn
  obtain ⟨hl, hr⟩ := hs (spatial p) (subset_closure hn.2)
    (YangMills.time p - μ) (subset_closure hn.1)
  rcases h with h|h <;> linarith

lemma cone_difference (p q : Spacetime)
    (hp : ‖spatial p‖ ≤ YangMills.time p)
    (hq : ‖spatial q‖ ≤ YangMills.time q) (ht : p ∈ Spectral.band (a/2)) :
    YangMills.time (p-q) + ‖spatial (p-q)‖ ≤ a := by
  have h : YangMills.time p < a/2 := ht.2
  rw [time_sub, spatial_sub]
  linarith [norm_sub_le (spatial p) (spatial q)]

end StressGap
