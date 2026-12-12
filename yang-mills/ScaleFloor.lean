import Reselect
import ThermalPressure

/-! A finite positive-energy excitation sets an upper limit on the
decay exponent of the three-length ratio. No gap assumption is used. -/
noncomputable section
namespace Physical
open Filter YangMills YangMills.Wilson WilsonStrip
open scoped Topology

variable {g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
  {B : Maxwell.Reference (November.source g)}
  {run : Construction (November.source g)}

lemma even_period (hr : run.Realizes B) (p : ℕ) : Even (run.family.period p).val := by
  obtain ⟨traj,_⟩ := hr
  exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (traj.periodFour p))

/-- On the same volume refinement one cannot have successful tests at
every positive rate. The excitation is chosen after the refinement. -/
theorem finite_rate (hr : run.Realizes B) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      Real.exp (-M * (run.family.period p).val) ≤ defect run.family N p := by
  have hev := even_period hr
  by_contra bad
  have fast (n : ℕ) : ∃ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      defect run.family N p < Real.exp (-((n:ℝ)+1) * (run.family.period p).val) := by
    intro h
    apply bad
    refine ⟨(n:ℝ)+1,by positivity,?_⟩
    filter_upwards [h] with p hp
    simpa only [not_frequently,not_lt] using hp
  obtain ⟨p,hi,hp⟩ := extraction_forall_of_frequently fast
  obtain ⟨_,L,values,hf,hc⟩ := hr
  have hh := hc p hi
  let V := run.refine p hi
  obtain ⟨P⟩ := hh.vacuumSectors
  have ho := hi.comp V.increasing
  obtain ⟨c,hc',he⟩ := (PhaseChoice.continuum ho hh P V.hierarchy.selected).excited
  let m := c * (24 * Real.cosh 10)
  have hd : 0 < 24 * Real.cosh 10 := mul_pos (by norm_num) (Real.cosh_pos _)
  have hm : 0 < m := mul_pos hc' hd
  have hpass : ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      defect run.family N ((p ∘ V.indices) k) <
        Real.exp (-m * (run.family.period ((p ∘ V.indices) k)).val) := by
    obtain ⟨K,hK⟩ := exists_nat_gt m
    apply Eventually.frequently
    filter_upwards [V.increasing.tendsto_atTop.eventually (eventually_ge_atTop K)] with k hk
    refine (hp (V.indices k)).mono fun N hN => hN.trans_le (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hk' : (K:ℝ) ≤ (V.indices k:ℝ) := by exact_mod_cast hk
    linarith
  have hgap := WilsonStrip.rate hf ho hh P hev hm hpass
  rw [show m / (24 * Real.cosh 10) = c from mul_div_cancel_right₀ c hd.ne'] at hgap
  exact he (hgap V.hierarchy.selected)

end Physical
