import CountSampleBase
import CountContrastExpansion

/-! Every term of the fourth moment of a spatial difference occurs
at four distinct physical times. -/
noncomputable section
namespace Count
open YangMills YangMills.Wilson Filter
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ}

theorem fourth_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) (v : C.Token) :
    ∃ b : ℝ, Tendsto (fun x : ℕ × ℕ => fourthDiff C v x.2 (o x.1) 0
      (hop C x.2 (o x.1))) (atTop.curry atTop) (𝓝 b) := by
  have ht : Function.Injective (fun i : Fin 4 => 2*i.val) := by
    intro i j h
    change 2 * i.val = 2 * j.val at h
    omega
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin 4 → Bool))
    (fun σ _ => (sampled_limit hf ho hc v ht σ).const_mul (sign4 σ))
  exact ⟨_,h⟩

end Count
