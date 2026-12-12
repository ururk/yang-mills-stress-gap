import ScaleWindow
import ScaleSlope
import SignSlope

/-! A uniform small-drop estimate extending to a logarithmic slope above
the Wilson running coefficient would yield tests at arbitrarily small
physical sizes. The scale floor precludes this on every realized run. -/

namespace Physical
open Filter YangMills YangMills.Wilson
open scoped Topology

variable {G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (November.source G)}
    {run : Construction (November.source G)}

/-- The violating half-side can exceed any fixed lattice cutoff while
remaining below any prescribed positive physical size. -/
theorem critical_above (hr : run.Realizes B) (c' : ℝ)
    (hc' : 2 * wilsonOneLoop B < c') (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∃ t : ℕ, 2 ≤ t ∧ T ≤ t ∧
      (t : ℝ) < ε * (run.family.denominator N).val ∧
      run.family.beta N p ≤ c' * Real.log t ∧
      1/1000 < drop run.family.haar (run.family.beta N p) t := by
  obtain ⟨a,ha,he⟩ := no_early_test hr
  obtain ⟨W,_⟩ := hr.2
  have hc : 0 < 2 * wilsonOneLoop B := mul_pos (by norm_num) W.positive
  have hδ : 0 < min a ε := lt_min ha hε
  have hd : Tendsto (fun N => ((run.family.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp run.family.denominatorStrict.tendsto_atTop
  filter_upwards [he] with p hp
  filter_upwards [hp, below_slope _ run.family.denominatorStrict hc hc' (Signs.running W p) hδ,
    (hd.const_mul_atTop hδ).eventually (eventually_gt_atTop (T : ℝ))] with N hN ht hT
  obtain ⟨t,h2,hu,hb⟩ := ht
  have hm : ((max T t : ℕ) : ℝ) < min a ε * (run.family.denominator N).val := by
    rw [Nat.cast_max]
    exact max_lt hT hu
  have hle (x : ℝ) (hx : min a ε ≤ x) :
      ((max T t : ℕ) : ℝ) < x * (run.family.denominator N).val :=
    hm.trans_le (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
  have h2' : 2 ≤ max T t := h2.trans (le_max_right _ _)
  refine ⟨max T t, h2', le_max_left _ _, hle ε (min_le_right _ _), ?_, ?_⟩
  · have ht0 : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    exact hb.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log ht0 (Nat.cast_le.mpr (le_max_right _ _))) (hc.trans hc').le)
  · exact lt_of_not_ge fun hu' => hN ⟨_, h2', (hle a (min_le_left _ _)).le, hu'⟩

theorem critical (hr : run.Realizes B) :
    ∀ c' : ℝ, 2 * wilsonOneLoop B < c' →
      ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∃ t : ℕ, 2 ≤ t ∧
        run.family.beta N p ≤ c' * Real.log t ∧
        1/1000 < drop run.family.haar (run.family.beta N p) t := by
  intro c' hc'
  filter_upwards [critical_above hr c' hc' 2 (show (0:ℝ) < 1 by norm_num)] with p hp
  filter_upwards [hp] with N hN
  obtain ⟨t,ht,_,_,hb,hd⟩ := hN
  exact ⟨t,ht,hb,hd⟩

end Physical
