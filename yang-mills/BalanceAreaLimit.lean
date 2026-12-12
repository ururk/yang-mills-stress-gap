import BalanceThermo
import BalanceLimit

/-! An area bound for doubling losses yields an inverse-length bound
on the excess of the finite pressure over its thermodynamic limit. -/
namespace Balance
open MeasureTheory Filter
open YangMills (GaugeGroup)
open scoped Topology WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β A : ℝ) (ha : 0 ≤ A)
    (hu : ∀ h : ℕ+, Physical.drop μ β (2*h.val) ≤ 16 * A * ((2*h.val : ℕ):ℝ)^3)

include hu in
omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
private theorem area_step (h : ℕ+) :
    pressure μ β (2*h.val) - pressure μ β (2*(2*h.val)) ≤ A / ((2*h.val : ℕ):ℝ) := by
  have hp : 2 ≤ 2*h.val := Nat.le_mul_of_pos_right 2 h.property
  have hn : 0 < ((2*h.val : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hs := hu h
  rw [drop_eq μ β hp] at hs
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 16 * ((2*h.val : ℕ):ℝ)^4 by positivity)
  exact hs.trans_eq (by field_simp)

include ha hu in
theorem area_even (h : ℕ+) :
    pressure μ β (2*h.val) - bulk μ β ≤ 2*A / ((2*h.val : ℕ):ℝ) := by
  let s (n : ℕ) := 2^n * (2*h.val)
  let P (n : ℕ) := pressure μ β (s n)
  have h0 : 0 < 2*h.val := by positivity
  have hs : Tendsto s atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => 2^n) (fun n => Nat.le_mul_of_pos_right _ h0)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  have hP : Tendsto P atTop (𝓝 (bulk μ β)) := (thermo μ β).comp hs
  have hstep (n : ℕ) : 0 ≤ P n - P (n+1) ∧
      P n - P (n+1) ≤ (A / ((2*h.val : ℕ):ℝ)) / 2^n := by
    let k : ℕ+ := ⟨2^n*h.val, by positivity⟩
    have hk : s n = 2*k.val := by
      change 2^n*(2*h.val) = 2*(2^n*h.val)
      ring
    have he : s (n+1) = 2*s n := by unfold s; rw [pow_succ]; ring
    unfold P
    rw [he]
    constructor
    · apply sub_nonneg.mpr
      exact pressure_mono μ β (by rw [hk]; exact Nat.le_mul_of_pos_right 2 k.property) (by omega)
    · calc
        _ ≤ A / (s n:ℝ) := by rw [hk]; exact area_step μ β A hu k
        _ = _ := by
          unfold s
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm, ← div_div]
  obtain ⟨L,hL,hl⟩ := limit (by positivity) hstep
  have he := (hl 0).2
  rw [tendsto_nhds_unique hL hP] at he
  simpa only [P, s, pow_zero, one_mul, div_one, mul_div_assoc] using he

include ha hu in
theorem area_limit (t : ℕ) (ht : 2 ≤ t) :
    0 ≤ pressure μ β t - bulk μ β ∧ pressure μ β t - bulk μ β ≤ 4*A/t := by
  refine ⟨sub_nonneg.mpr (bulk_le μ β ht), ?_⟩
  let h : ℕ+ := ⟨t/2,by omega⟩
  have hl : 2 ≤ 2*h.val := Nat.le_mul_of_pos_right 2 h.property
  have hu' : 2*h.val ≤ t := by change 2*(t/2) ≤ t; omega
  have hv : (t:ℝ) ≤ 2*((2*h.val : ℕ):ℝ) := by
    exact_mod_cast (show t ≤ 2*(2*h.val) by change t ≤ 2*(2*(t/2)); omega)
  refine (sub_le_sub (pressure_mono μ β hl hu') le_rfl).trans ((area_even μ β A ha hu h).trans ?_)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
  linarith only [mul_le_mul_of_nonneg_left hv ha]

end Balance
