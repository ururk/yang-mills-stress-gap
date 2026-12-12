import PressureSeed
import ThermalPressure

/-! Identify the rectangular normalizations with the actual cyclic
integrals of the two-unit time strip used by the stress proof. -/
noncomputable section
namespace WilsonStrip
open MeasureTheory Pressure YangMills
open scoped WilsonCut

variable {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ)

def boxes := Rect.logZ C.haar (C.beta N p) (C.denominator N)

theorem box_at {H : ℕ} (hP : (C.period p).val = 2*H) (hH : 2 ≤ H) {k : ℕ} (hk : 1 ≤ k) :
    boxes C N p (frame H k) = Real.log (Z C N p (H*k)) := by
  let _ := C.probability
  let _ := C.invariantHaar
  have h := Rect.represent C.haar (C.beta N p) (C.denominator N)
    (show cube 2 ≤ cube H from fun _ => hH) (frame_start hk H) (frame_along H k)
  rw [show frame H k timeAxis = H*k by simp [frame], Rect.oriented,
    Rect.on_cube (C.denominator N) hH hP] at h
  unfold boxes Rect.logZ
  rw [h]
  rfl

theorem box_ratio {H : ℕ} (hP : (C.period p).val = 2*H) (hH : 2 ≤ H) :
    defect C N p = Real.exp (Pressure.residual (boxes C N p) H) - 1 := by
  have h₁ := box_at C N p hP hH (by decide : 1 ≤ 1)
  rw [show frame H 1 = cube H by simp [frame,cube],mul_one] at h₁
  have hz : 0 < Z C N p H := positive_partition C N p _ (by omega)
  have hy : 0 < Z C N p (H*2) := positive_partition C N p _ (by omega)
  have hu : 0 < Z C N p (H*3) := positive_partition C N p _ (by omega)
  unfold defect Pressure.residual
  rw [show (C.period p).val / 2 = H by omega,h₁,box_at C N p hP hH (by decide : 1 ≤ 2),
    box_at C N p hP hH (by decide : 1 ≤ 3), Real.exp_add,Real.exp_sub,Real.exp_log hz,
    Real.exp_log hu,show 2 * Real.log (Z C N p (H*2)) = Real.log ((Z C N p (H*2))^2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hy _)]
  ring

end WilsonStrip
