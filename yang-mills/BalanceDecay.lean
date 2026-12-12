import BalanceThermo

/-! A small drop at one length gives exponential decay of the total
excess at every larger length, without a divisibility assumption. -/
noncomputable section
namespace Balance
open MeasureTheory
open YangMills (GaugeGroup)

variable {g : GaugeGroup} (μ : Measure g.image) (β : ℝ)

def total (t : ℕ) := (t:ℝ)^4 * (pressure μ β t - bulk μ β)

variable [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem total_nonneg {t : ℕ} (ht : 2 ≤ t) : 0 ≤ total μ β t :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (bulk_le μ β ht))

private theorem between {s H : ℕ} (hs : 2 ≤ s) (hH : s ≤ H)
    (hu : Physical.drop μ β s ≤ 1/1000) {a : ℝ} (ha : 0 < a)
    (hb : 500 * Physical.drop μ β s ≤ Real.exp (-(4*a) * s)) :
    total μ β H ≤ Real.exp (-a * (2 * (H:ℝ))) := by
  have hd := drop_nonneg μ β hs
  by_cases h : H < 2*s
  · have hh : (H:ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast h.le
    have hv : (H:ℝ)^4 ≤ 16*(s:ℝ)^4 := by
      calc
        _ ≤ (2*(s:ℝ))^4 := by gcongr
        _ = _ := by ring
    calc
      _ ≤ 16 * (s:ℝ)^4 * (pressure μ β s - bulk μ β) :=
        mul_le_mul hv (sub_le_sub_right (pressure_mono μ β hs hH) _) (sub_nonneg.mpr (bulk_le μ β (hs.trans hH)))
          (by positivity)
      _ ≤ 16/15 * Physical.drop μ β s := upper μ β hs hu
      _ ≤ 500 * Physical.drop μ β s := mul_le_mul_of_nonneg_right (by norm_num) hd
      _ ≤ _ := hb.trans (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh ha.le]))
  have hh : 2*s ≤ H := le_of_not_gt h
  have he : 500 * Physical.drop μ β (2*s) ≤ Real.exp (-(4*a) * ((2*s:ℕ):ℝ)) := by
    have hq : Physical.drop μ β (2*s) ≤ 480 * (Physical.drop μ β s)^2 :=
      Pressure.measured_double μ β 1 hs hu
    push_cast
    rw [show -(4*a) * (2*(s:ℝ)) = -(4*a) * s + -(4*a) * s by ring, Real.exp_add]
    nlinarith only [hq, mul_self_le_mul_self (by positivity) hb, sq_nonneg (Physical.drop μ β s)]
  have hu' : Physical.drop μ β (2*s) ≤ 1/1000 :=
    (Flow.improve μ hs hu).trans (by norm_num)
  exact between (s:=2*s) (by omega) hh hu' ha he
termination_by H - s
decreasing_by omega

theorem decay {s H : ℕ} (hs : 2 ≤ s) (hH : s ≤ H) (hu : Physical.drop μ β s ≤ 1/1000) :
    total μ β H ≤ Real.exp (-Pressure.rate s * (2 * (H:ℝ))) := by
  apply between μ β hs hH hu (Pressure.rate_pos hs)
  have h : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show -(4*Pressure.rate s) * s = -Real.log 2 by unfold Pressure.rate; field_simp,
    Real.exp_neg, Real.exp_log (by norm_num)]
  linarith only [hu]

end Balance
