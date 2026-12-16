import FrostBase
import FrostGeometry
import FrostGaussian

/-! The Haar pushforward in the ambient matrix space has the same
Gaussian mass about every group point. Moving an arbitrary center to
its nearest group point increases all distances by at most a factor two. -/
noncomputable section
namespace Frost
open MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

omit [IsProbabilityMeasure μ] in
private theorem move_center {β : ℝ} (f : g.image → Ambient g) (hf : Continuous f)
    (he : ∀ u v, ‖f v - f u‖^2 = β/4 * Mirror.w (u⁻¹ * v)) (y : Ambient g) :
    (∫ v, Real.exp (-384 * ‖y - f v‖^2) ∂μ) ≤ z μ (24 * β) := by
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    ((continuous_const (y:=y)).sub hf).norm.continuousOn
  let W (v : g.image) := Real.exp (-(24 * β) * Mirror.w v)
  have hW : Continuous W := weight_cont g _
  have hi : Integrable (fun v => W (u⁻¹ * v)) μ :=
    (hW.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine le_trans ?_ (integral_mul_left_eq_self (μ:=μ) W u⁻¹).le
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) hi
    (ae_of_all _ fun v => ?_)
  have hm : ‖y - f u‖ ≤ ‖y - f v‖ := hu (Set.mem_univ v)
  have hs : ‖f v - f u‖ ≤ ‖y - f v‖ + ‖y - f v‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub (f v) y (f u)).trans ?_
    rw [norm_sub_rev (f v)]
    exact add_le_add le_rfl hm
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rw [he] at hsq
  apply Real.exp_le_exp.mpr
  linarith only [hsq]

theorem doubling : ∃ C : ℝ, 1 ≤ C ∧ ∀ β ≥ 1, z μ (β / 2) ≤ C * z μ (24 * β) := by
  obtain ⟨C,hC,h⟩ := gaussian_bound (Ambient g)
  refine ⟨C,hC,?_⟩
  intro β hβ
  obtain ⟨f,hf,h0,he⟩ := embedding (zero_le_one.trans hβ) g
  have h' := h μ f hf (z μ (24 * β)) (z_pos _ _).le (move_center μ f hf he)
  have hw (v : g.image) : -2 * ‖f v‖^2 = -(β / 2) * Mirror.w v := by
    have hv := he 1 v
    rw [h0,sub_zero,inv_one,one_mul] at hv
    rw [hv]
    ring
  simp_rw [hw] at h'
  exact h'

end Frost
