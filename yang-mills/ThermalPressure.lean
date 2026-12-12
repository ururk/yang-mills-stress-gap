import ThermalTarget
import ThermalConvex
import ThermalPositive

/-! The unmarked condition written as a dimensionless three-length
partition ratio. All three experiments reuse the same lattice spacing,
bare coupling and spatial volume. -/
noncomputable section
namespace WilsonStrip
open WilsonCut YangMills YangMills.Wilson Thermal Filter WilsonPair
variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ}

/-- The time length in this definition is twice the argument H. -/
def Z (C : WilsonFamily g) (N p H : ℕ) : ℝ :=
  partition (law C N p) (empty C N p) H

def defect (C : WilsonFamily g) (N p : ℕ) : ℝ :=
  let H := (C.period p).val / 2
  Z C N p H * Z C N p (H*3) / (Z C N p (H*2))^2 - 1

theorem defect_nonneg (C : WilsonFamily g) (N p : ℕ) (h : 2 ≤ (C.period p).val) :
    0 ≤ defect C N p := by
  let := C.probability
  let H := (C.period p).val / 2
  have hH : 0 < H := by unfold H; omega
  have hy : 0 < Z C N p (H*2) := positive_partition C N p _ (by omega)
  have hK : Positive (empty C N p) := strip_pos (law C N p) (halfWeight C N p)
  change 0 ≤ Z C N p H * Z C N p (H*3) / (Z C N p (H*2))^2 - 1
  rw [sub_nonneg, le_div_iff₀ (pow_pos hy _), one_mul]
  exact log_convex _ hK hH

theorem condition_iff (C : WilsonFamily g) (N p : ℕ) (m : ℝ)
    (ev : Even (C.period p).val) :
    Condition C N p (Real.exp (-m/2)) ↔
      defect C N p < Real.exp (-m * (C.period p).val) := by
  let H := (C.period p).val / 2
  have he : (C.period p).val = 2*H := (Nat.mul_div_cancel' (even_iff_two_dvd.mp ev)).symm
  have hH : 0 < H := by
    have hh : 0 < (C.period p).val := (C.period p).property
    rw [he] at hh
    exact Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hh; exact lt_irrefl _ hh)
  have hy : 0 < Z C N p (H*2) := positive_partition C N p _ (by omega)
  have hz : 0 < Z C N p H := positive_partition C N p H hH
  have hpow : (Real.exp (-m/2) ^ H)^4 = Real.exp (-m * (C.period p).val) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul,he]
    push_cast
    congr 1
    ring
  change (0 < Z C N p H ∧ 0 < Z C N p (H*2) ∧
    Z C N p H * Z C N p (H*3) < (1+(Real.exp (-m/2)^H)^4)*(Z C N p (H*2))^2) ↔
    Z C N p H * Z C N p (H*3) / (Z C N p (H*2))^2 - 1 < _
  rw [and_iff_right hz,and_iff_right hy,hpow,sub_lt_iff_lt_add,div_lt_iff₀ (pow_pos hy _),add_comm _ 1]

/-- The only additional estimate beyond the realized construction. -/
def Exponential (C : WilsonFamily g) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∃ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    defect C N p < Real.exp (-m * (C.period p).val)

theorem passes (ev : ∀ p, Even (C.period p).val) (ht : Exponential C) : Pass C := by
  obtain ⟨m,hm,h⟩ := ht
  refine ⟨_,Real.exp_pos (-m/2),Real.exp_lt_one_iff.mpr (by linarith),?_⟩
  exact h.mono fun p hp => hp.mono fun N hN => (condition_iff C N p m (ev p)).mpr hN

theorem rate (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (P : Reconstruction.Phases T)
    (ev : ∀ p, Even (C.period p).val) {m : ℝ} (hm : 0 < m)
    (h : ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      defect C N (o k) < Real.exp (-m * (C.period (o k)).val)) :
    CommonGap P (m / (24 * Real.cosh 10)) := by
  have hs := WilsonStrip.gap hf ho hc P ev (Real.exp_pos (-m/2))
    (Real.exp_lt_one_iff.mpr (by linarith))
    (h.mono fun k hk => hk.mono fun N hN => (condition_iff C N (o k) m (ev _)).mpr hN)
  rw [StressGap.width, Real.log_exp, show -(-m/2)/2/(6*Real.cosh 10) =
      m/(24*Real.cosh 10) by ring] at hs
  exact hs

theorem target_of_defect
    (input : ∀ g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      g.IsSimple → ∃ (B : Maxwell.Reference (November.source g))
        (run : Construction (November.source g)), run.Realizes B ∧ Exponential run.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_partitions
  intro g hg
  obtain ⟨B,run,hr,ht⟩ := input g hg
  refine ⟨B,run,hr,passes ?_ ht⟩
  intro p
  obtain ⟨traj,_⟩ := hr
  exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (traj.periodFour p))

end WilsonStrip
