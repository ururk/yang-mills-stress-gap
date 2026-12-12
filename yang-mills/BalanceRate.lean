import BalanceSurface
import BalanceAreaLimit
import BalanceAreaLimitRunning
import OrbitShellLog

/-! The extensive terms cancel up to a surface contribution. The resulting
bound on the pressure per cell is uniform in the prescribed period. -/
noncomputable section
namespace Balance
open MeasureTheory Filter YangMills YangMills.Wilson
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem rate :
    ∃ A D : ℝ, 0 < A ∧ 0 ≤ D ∧ ∀ β ≥ 1, ∀ t : ℕ, 2 ≤ t →
      0 ≤ pressure μ β t - bulk μ β ∧
      pressure μ β t - bulk μ β ≤ 4 * (A + D * Real.log β) / t := by
  obtain ⟨a,d,ha,hd,hl⟩ := Orbit.rate μ
  refine ⟨64*a,64*d,by positivity,by positivity,?_⟩
  intro β hb t ht
  have hh := Real.log_nonneg hb
  rw [mul_assoc (64:ℝ) d, ← mul_add]
  exact area_limit μ β _ (by positivity)
    (fun h => surface μ β h (zero_le_one.trans hb) (hl β hb)) t ht

theorem shell_surface (hg : g.IsSimple) {ε : ℝ} (he : 0 < ε) :
    ∃ A D : ℝ, 0 < A ∧ 0 ≤ D ∧ ∀ᶠ β : ℝ in atTop, ∀ t : ℕ, 2 ≤ t →
      -ε < Orbit.core μ β t ∧
      Orbit.core μ β t < 64 * (A + D * Real.log β) * (t:ℝ)^3 + ε := by
  obtain ⟨A,D,ha,hd,hu⟩ := rate μ
  refine ⟨A,D,ha,hd,?_⟩
  filter_upwards [Orbit.core_error μ hg he, eventually_ge_atTop 1] with β hb hl t ht
  have hm := (hu β hl t ht).2
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hm) (pow_nonneg hp.le 3)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (hb t)
  constructor
  · linarith only [h₂,drop_nonneg μ β ht]
  · linarith only [h₁,lower μ β ht,hx]

variable {B : Maxwell.Reference g} {C : WilsonFamily g}

theorem uniform (W : WilsonData B C) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p t : ℕ, 2 ≤ t → a * (C.denominator N).val ≤ (t:ℝ) →
      0 ≤ pressure C.haar (C.beta N p) t - bulk C.haar (C.beta N p) ∧
      pressure C.haar (C.beta N p) t - bulk C.haar (C.beta N p) < ε := by
  let _ := C.probability
  let _ := C.invariantHaar
  obtain ⟨A,D,hA,hD,hu⟩ := rate C.haar
  filter_upwards [Orbit.late_beta W 1, area_running W A D (mul_pos he ha)] with N hb hN p t ht hs
  obtain ⟨h₁,h₂⟩ := hu _ (hb p) t ht
  refine ⟨h₁,h₂.trans_lt ?_⟩
  have hd := Nat.cast_pos (α:=ℝ) |>.mpr (C.denominator N).property
  rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < t))]
  have hx := (div_lt_iff₀ hd).mp (hN p)
  rw [mul_assoc ε] at hx
  exact hx.trans_le (mul_le_mul_of_nonneg_left hs he.le)

end Balance
