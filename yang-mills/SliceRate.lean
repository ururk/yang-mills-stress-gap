import SliceLocalTarget
import SliceScale

/-! A fixed exponential rate in lattice units would make the test
succeed too early on every realized continuum trajectory. -/
noncomputable section
namespace Slice
open scoped WilsonCut
open YangMills YangMills.Wilson MeasureTheory Filter Physical

variable {g : GaugeGroup} (μ : Measure g.image) (β : ℝ) (h : ℕ+)

def Envelope (b : ℝ) : Prop :=
  ∀ i : Fin 4, ∃ e f : Listing h i, Weak μ β h i (path e) (path f) (fun _ _ => b)

theorem weaken {b : ℝ} (hw : Envelope μ β h b)
    (hb : ∀ i, b ≤ 1/(250*((boundary h i).card:ℝ))) : LocalTest μ β h := by
  intro i
  obtain ⟨e,f,he⟩ := hw i
  refine ⟨e,f,?_⟩
  intro j hj k hk z w s hs t ht
  exact (he j hj k hk z w s hs t ht).trans (hb i)

theorem lattice_rate {C q : ℝ} (hC : 0 ≤ C) (hq : 0 < q) (hq' : q < 1) :
    ∃ H : ℕ, ∀ d : ℕ+, H ≤ d.val → ∀ b : ℝ,
      Envelope μ b d (C * q^(2*d.val-2)) → LocalTest μ b d := by
  obtain ⟨H,hH⟩ := scale hC hq hq'
  exact ⟨H,fun d hd b he => weaken μ b d he (hH d hd)⟩

variable {G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (November.source G)}
    {run : Construction (November.source G)}

theorem rate_obstruction (hr : run.Realizes B) {C q : ℝ} (hC : 0 ≤ C)
    (hq : 0 < q) (hq' : q < 1) :
    ∃ a : ℝ, 0 < a ∧ ∃ H : ℕ, ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      ∀ d : ℕ+, H ≤ d.val → ((2*d.val:ℕ):ℝ) ≤ a * (run.family.denominator N).val →
        ¬ Envelope run.family.haar (run.family.beta N p) d (C * q^(2*d.val-2)) := by
  obtain ⟨H,hH⟩ := lattice_rate run.family.haar hC hq hq'
  obtain ⟨a,ha,hs⟩ := short_links hr
  refine ⟨a,ha,H,?_⟩
  filter_upwards [hs] with p hp
  filter_upwards [hp] with N hn d hd hu he
  obtain ⟨i,hi⟩ := hn d hu
  obtain ⟨e,f,hf⟩ := hH d hd _ he i
  exact hi e f hf

theorem fixed_lattice_failure (hr : run.Realizes B) {C q : ℝ} (hC : 0 ≤ C)
    (hq : 0 < q) (hq' : q < 1) :
    ∃ H : ℕ, ∀ d : ℕ+, H ≤ d.val → ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      ¬ Envelope run.family.haar (run.family.beta N p) d (C * q^(2*d.val-2)) := by
  obtain ⟨a,ha,H,he⟩ := rate_obstruction hr hC hq hq'
  have hd : Tendsto (fun n => a * ((run.family.denominator n).val : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp run.family.denominatorStrict.tendsto_atTop).const_mul_atTop ha
  refine ⟨H,fun d h => ?_⟩
  filter_upwards [he] with p hp
  filter_upwards [hp, hd.eventually (eventually_ge_atTop ((2*d.val:ℕ):ℝ))] with N hn hu
  exact hn d h hu

end Slice
