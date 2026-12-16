import ChessMoment
import OrbitGlobal
import BondHaar

/-! The single-link integral and its elementary bounds. -/
noncomputable section
namespace Frost
open MeasureTheory
open YangMills (GaugeGroup)
open scoped Classical WilsonCut Matrix.Norms.Frobenius

variable {g : GaugeGroup} (μ : Measure g.image)

def z (t : ℝ) := ∫ v, Real.exp (-t * Mirror.w v) ∂μ

theorem weight_cont (g : GaugeGroup) (t : ℝ) :
    Continuous (fun v : g.image => Real.exp (-t * Mirror.w v)) := by
  have ht : Continuous (fun u : g.image => u.val.val) :=
    continuous_id.subtype_val.subtype_val
  exact (continuous_const.mul (continuous_const.sub
    ((Complex.continuous_re.comp ht.matrix_trace).div_const _))).rexp

variable [IsProbabilityMeasure μ]

theorem z_pos (t : ℝ) : 0 < z μ t :=
  Slice.definite μ (weight_cont g t) (fun _ => Real.exp_pos _)

theorem z_le_one {t : ℝ} (ht : 0 ≤ t) : z μ t ≤ 1 := by
  calc
    _ ≤ ∫ _ : g.image, (1:ℝ) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (integrable_const _) (ae_of_all _ fun v => Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (Mirror.w_nonneg v)))
    _ = 1 := by simp

end Frost
