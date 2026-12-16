import BalanceRate

/-! Passing from an area estimate valid above a coupling-dependent threshold
to a pressure bound with a fixed coefficient at every physical scale. -/
noncomputable section
namespace Frost
open MeasureTheory Filter Balance YangMills YangMills.Wilson
open scoped WilsonCut Topology

variable {g : GaugeGroup} (μ : Measure g.image) {K β : ℝ}

def Surface (K : ℝ) : Prop :=
  ∀ β ≥ (1:ℝ), ∀ h : ℕ+, Real.log β ≤ 4 * (h.val:ℝ) →
    Physical.drop μ β (2*h.val) ≤ 16 * K * ((2*h.val : ℕ):ℝ)^3

/-- The corrected pressure increases on admissible dyadic steps. -/
private theorem corrected_step (hs : Surface μ K) (hb : 1 ≤ β) (h : ℕ+)
    (hl : Real.log β ≤ 4 * (h.val:ℝ)) :
    let t := 2*h.val
    pressure μ β t - 2*K/t ≤ pressure μ β (2*t) - 2*K/((2*t:ℕ):ℝ) := by
  let t := 2*h.val
  have ht : 2 ≤ t := Nat.le_mul_of_pos_right 2 h.property
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd := hs β hb h hl
  rw [drop_eq μ β ht] at hd
  have h₁ : pressure μ β t - pressure μ β (2*t) ≤ K / t := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 16 * (t:ℝ)^4 by positivity)
    exact hd.trans_eq (by field_simp; rfl)
  have h₂ : 2*K/((2*t:ℕ):ℝ) = K/t := by push_cast; field_simp
  change pressure μ β t - 2*K/t ≤ pressure μ β (2*t) - 2*K/((2*t:ℕ):ℝ)
  rw [h₂, mul_div_assoc]
  linarith only [h₁]

variable [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

private theorem pressure_even (hk : 0 ≤ K) (hs : Surface μ K) (hb : 1 ≤ β)
    (h : ℕ+) (hl : Real.log β ≤ 4 * (h.val:ℝ)) :
    pressure μ β (2*h.val) - bulk μ β ≤ 2*K / ((2*h.val : ℕ):ℝ) := by
  let s (n : ℕ) := 2^n * (2*h.val)
  have ht : Tendsto s atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => 2^n)
      (fun n => Nat.le_mul_of_pos_right _ (show 0 < 2*h.val by positivity))
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  have hm : Monotone (fun n => pressure μ β (s n) - 2*K/(s n:ℝ)) := by
    apply monotone_nat_of_le_succ
    intro n
    let k : ℕ+ := ⟨2^n*h.val, by positivity⟩
    have hh : h.val ≤ k.val := Nat.le_mul_of_pos_left _ (by positivity)
    have hs₁ : s n = 2*k.val := by
      change 2^n*(2*h.val) = 2*(2^n*h.val)
      ring
    have hs₂ : s (n+1) = 2*s n := by unfold s; rw [pow_succ]; ring
    rw [hs₂, hs₁]
    exact corrected_step μ hs hb k
      (hl.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num)))
  apply sub_le_comm.mp
  apply ge_of_tendsto ((thermo μ β).comp ht)
  refine Eventually.of_forall fun n => ?_
  have h0 : s 0 = 2*h.val := by simp [s]
  rw [← h0]
  exact (hm (Nat.zero_le n)).trans (sub_le_self _ (by positivity))

theorem pressure_bound (hk : 0 ≤ K) (hs : Surface μ K) (hb : 1 ≤ β)
    (t : ℕ) (ht : 2 ≤ t) (hl : Real.log β ≤ (t:ℝ)) :
    0 ≤ pressure μ β t - bulk μ β ∧ pressure μ β t - bulk μ β ≤ 4*K/t := by
  refine ⟨sub_nonneg.mpr (bulk_le μ β ht), ?_⟩
  let h : ℕ+ := ⟨t/2,by omega⟩
  have h₂ : 2 ≤ 2*h.val := Nat.le_mul_of_pos_right 2 h.property
  have hu : 2*h.val ≤ t := by change 2*(t/2) ≤ t; omega
  have hv : (t:ℝ) ≤ 4*(h.val:ℝ) := by
    exact_mod_cast (show t ≤ 4*h.val by change t ≤ 4*(t/2); omega)
  refine (sub_le_sub (pressure_mono μ β h₂ hu) le_rfl).trans
    ((pressure_even μ hk hs hb h (hl.trans hv)).trans ?_)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hv hk]

variable {B : Maxwell.Reference g} {C : WilsonFamily g}

theorem pressure_running (W : WilsonData B C) (hk : 0 ≤ K) (hs : Surface C.haar K)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N in atTop, ∀ p t : ℕ, 2 ≤ t → a * (C.denominator N).val ≤ (t:ℝ) →
      0 ≤ pressure C.haar (C.beta N p) t - bulk C.haar (C.beta N p) ∧
      pressure C.haar (C.beta N p) t - bulk C.haar (C.beta N p) ≤ 4*K/t := by
  let _ := C.probability
  let _ := C.invariantHaar
  filter_upwards [Orbit.late_beta W 1, area_running W 0 1 ha] with N hb hN p t ht hl
  apply pressure_bound C.haar hk hs (hb p) t ht
  have hd := Nat.cast_pos (α:=ℝ) |>.mpr (C.denominator N).property
  have hu : 4 * Real.log (C.beta N p) < (t:ℝ) := by
    simpa only [zero_add, one_mul] using ((div_lt_iff₀ hd).mp (hN p)).trans_le hl
  exact (le_mul_of_one_le_left (Real.log_nonneg (hb p)) (by norm_num : (1:ℝ) ≤ 4)).trans hu.le

end Frost
