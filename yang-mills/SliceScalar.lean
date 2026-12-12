import SliceInfo

/-! Reciprocal likelihoods integrate to one. This removes the linear
term in a bound on the expected logarithm of a likelihood ratio. -/
noncomputable section
namespace Slice
open MeasureTheory

theorem log_quadratic {r : ℝ} (hr : 0 < r) :
    0 ≤ Real.log r - 1 + r⁻¹ ∧
    Real.log r - 1 + r⁻¹ ≤ (1 + r⁻¹) * (Real.log r)^2 := by
  have hu := Real.log_le_sub_one_of_pos hr
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at hl
  constructor
  · linarith only [hl]
  calc
    _ ≤ (1-r⁻¹)*Real.log r := by
      field_simp
      linarith only [hu]
    _ ≤ (1+r⁻¹)*(Real.log r)^2 := by
      rcases le_total 0 (Real.log r) with he|he
      · have h1 := mul_le_mul_of_nonneg_right (show 1-r⁻¹ ≤ Real.log r by linarith) he
        linarith only [h1, mul_nonneg (inv_nonneg.mpr hr.le) (sq_nonneg (Real.log r))]
      have h2 : r⁻¹ * Real.log r ≤ 1-r⁻¹ := by
        field_simp
        linarith only [hu]
      linarith only [mul_le_mul_of_nonpos_right h2 he, sq_nonneg (Real.log r)]

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {p r : Y → ℝ}

def energy (ν : Measure Y) (p r : Y → ℝ) :=
  ∫ y, (p y + p y / r y) * (Real.log (r y))^2 ∂ν

theorem quadratic (hc : Continuous p) (hp : ∀ y, 0 < p y)
    (hd : Continuous r) (hr : ∀ y, 0 < r y)
    (hi : (∫ y, p y / r y ∂ν) = ∫ y, p y ∂ν) :
    0 ≤ (∫ y, p y * Real.log (r y) ∂ν) ∧
      (∫ y, p y * Real.log (r y) ∂ν) ≤ energy ν p r := by
  have hq : Continuous (fun y => p y / r y) := hc.div hd (fun y => (hr y).ne')
  have hl := hd.log (fun y => (hr y).ne')
  have he := compact_int (μ:=ν) ((hc.add hq).mul (hl.pow 2))
  have h1 : Integrable (fun y => p y * Real.log (r y)) ν := compact_int (μ:=ν) (hc.mul hl)
  have h2 := compact_int (μ:=ν) hc
  have h3 := compact_int (μ:=ν) hq
  have hn : (∫ y, p y * Real.log (r y) - p y + p y / r y ∂ν) =
      ∫ y, p y * Real.log (r y) ∂ν := by
    rw [integral_add (h1.sub' h2) h3, integral_sub h1 h2, hi, sub_add_cancel]
  rw [← hn]
  constructor
  · apply integral_nonneg
    intro y
    have hx := mul_nonneg (hp y).le (log_quadratic (hr y)).1
    dsimp
    rw [div_eq_mul_inv]
    linarith only [hx]
  apply integral_mono ((h1.sub' h2).add h3) he
  intro y
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left (log_quadratic (hr y)).2 (hp y).le]

theorem energy_cap (hc : Continuous p) (hp : ∀ y, 0 < p y)
    (hd : Continuous r) (hr : ∀ y, 0 < r y)
    (hi : (∫ y, p y / r y ∂ν) = ∫ y, p y ∂ν) (hn : (∫ y, p y ∂ν) = 1)
    {d : ℝ} (hb : ∀ y, |Real.log (r y)| ≤ d) : energy ν p r ≤ 2*d^2 := by
  have hq : Continuous (fun y => p y / r y) := hc.div hd (fun y => (hr y).ne')
  have hl := hd.log (fun y => (hr y).ne')
  have he := compact_int (μ:=ν) ((hc.add hq).mul (hl.pow 2))
  have hh := compact_int (μ:=ν) (hc.add hq)
  have hm : energy ν p r ≤ (∫ y, (p y + p y/r y)*d^2 ∂ν) := by
    apply integral_mono he (hh.mul_const _)
    intro y
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hb y).trans (le_abs_self d)))
      (add_nonneg (hp y).le (div_nonneg (hp y).le (hr y).le))
  rw [integral_mul_const, integral_add (compact_int hc) (compact_int hq), hi,hn] at hm
  norm_num at hm
  exact hm

end Slice
