import MirrorPressure

/-! A bound on the parameter set where the squared speed is large. -/
noncomputable section
namespace Mirror
open MeasureTheory Set

theorem tail_bound {q : ℝ → ℝ} (hc : Continuous q) {B d : ℝ}
    (hd : 0 ≤ d) (hb : ∀ s, Real.sqrt (q s) ≤ B) :
    (∫ s in (0:ℝ)..1, Real.sqrt (q s)) ≤
      d + volume.real ({s | d^2 < q s} ∩ Ioo 0 1) * B := by
  let E := {s | d^2 < q s}
  have he : MeasurableSet E := measurableSet_lt measurable_const hc.measurable
  let ν := volume.restrict (Ioo (0:ℝ) 1)
  have hi : Integrable (fun s => Real.sqrt (q s)) ν :=
    hc.sqrt.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hj : Integrable (fun _ : ℝ => d) ν := integrable_const d
  have hk := (integrable_const (μ:=ν) B).indicator he
  have hh (s : ℝ) : Real.sqrt (q s) ≤ d + E.indicator (fun _ => B) s := by
    by_cases hs : s ∈ E
    · rw [indicator_of_mem hs]
      exact (hb s).trans (le_add_of_nonneg_left hd)
    rw [indicator_of_notMem hs, add_zero]
    exact (Real.sqrt_le_iff).mpr ⟨hd,not_lt.mp hs⟩
  have bound := integral_mono hi (hj.add hk) hh
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply le_trans bound
  simp only [Pi.add_apply]
  rw [integral_add hj hk, integral_indicator_const B he]
  unfold ν
  rw [setIntegral_const, measureReal_restrict_apply he, Real.volume_real_Ioo_of_le zero_le_one,
    sub_zero, one_smul, smul_eq_mul]

end Mirror
