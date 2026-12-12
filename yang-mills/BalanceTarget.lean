import BalanceRate
import BalanceWindow

/-! On a realized trajectory, arbitrarily small errors per cell coexist
with a fixed positive total error at some positive physical sizes. -/
noncomputable section
namespace Balance
open YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

private theorem rounding {x : ℝ} (hx : 4 ≤ x) :
    ∃ t : ℕ, 2 ≤ t ∧ x/2 ≤ (t:ℝ) ∧ (t:ℝ) ≤ x := by
  have ht := Nat.lt_floor_add_one x
  have hl : 2 ≤ (⌊x⌋₊:ℝ) := by linarith only [hx,ht]
  exact ⟨⌊x⌋₊,by exact_mod_cast hl,by linarith only [hx,ht],Nat.floor_le (by linarith only [hx])⟩

variable {G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (November.source G)}
    {run : Construction (November.source G)}

theorem separation (hr : run.Realizes B) :
    ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      ∃ t : ℕ, 2 ≤ t ∧ a/2 * (run.family.denominator N).val ≤ (t:ℝ) ∧
        (t:ℝ) ≤ a * (run.family.denominator N).val ∧
        pressure run.family.haar (run.family.beta N p) t -
          bulk run.family.haar (run.family.beta N p) < ε ∧
        1/16000 < total run.family.haar (run.family.beta N p) t := by
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  obtain ⟨a,ha,he⟩ := Physical.no_early_test hr
  obtain ⟨W,_⟩ := hr.2
  have hd : Tendsto (fun N => ((run.family.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp run.family.denominatorStrict.tendsto_atTop
  refine ⟨a,ha,?_⟩
  intro ε hε
  filter_upwards [he] with p hp
  filter_upwards [hp,uniform W (half_pos ha) hε,
    (hd.const_mul_atTop ha).eventually (eventually_ge_atTop 4)] with N hn hu hl
  obtain ⟨t,ht,hx,hy⟩ := rounding hl
  have hb : a/2 * (run.family.denominator N).val ≤ (t:ℝ) := by
    rw [div_mul_eq_mul_div]
    exact hx
  exact ⟨t,ht,hb,hy,(hu p t ht hb).2,lt_of_not_ge fun hs => hn ⟨t,ht,hy,test _ _ ht hs⟩⟩

theorem target_of_fixed
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧ Fixed run.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply Physical.target_of_window
  intro H hH
  obtain ⟨b,r,hr,hh⟩ := input H hH
  obtain ⟨K,hK,he⟩ := fixed_pass hh
  exact ⟨b,r,hr,K,hK,Physical.direct he⟩

end Balance
