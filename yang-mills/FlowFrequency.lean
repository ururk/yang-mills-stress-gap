import FlowBoundary

/-! Realization forces large positive finite-size energy differences
on a positive fraction of the dyadic scales. -/
noncomputable section
namespace Flow
open YangMills YangMills.Wilson MeasureTheory Filter Finset
open scoped Classical

variable {g : GaugeGroup} {μ : Measure g.image}

def Surge (μ : Measure g.image) (b : ℕ → ℝ) (a : ℝ) (j : ℕ) : Prop :=
  ∃ β ∈ Set.Ioo (b (size j)) (b (size (j+1))), Band μ (size (j+1)) β ∧
    13/25000 < response μ (size (j+1)) β * a

theorem Boundary.many [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {b : ℕ → ℝ} {s a c : ℝ} (hb : Boundary μ b) (he : Envelope b s)
    (hc : s * Real.log 2 < c) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, (1-c/a)*n < (((range n).filter (Surge μ b a)).card:ℝ) := by
  let x := fun j => b (size j)
  have hi : StrictMono x := strictMono_nat_of_lt_succ fun j => by
    unfold x
    rw [size_next]
    exact hb.doubling (size_ge j)
  apply frequency (x:=x) (hb _ (size_ge 0)).1 hi ha (dyadic he hc)
  intro j hj
  have hj' := hi (Nat.lt_succ_self j)
  unfold x at hj hj'
  unfold Surge
  rw [size_next] at hj hj' ⊢
  obtain ⟨β,hβ,hb',hr⟩ := hb.surge (size_ge j)
  have hp : 0 < response μ (2 * size j) β :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hr) (sub_nonneg.mpr hj'.le)
  exact ⟨β,hβ,hb',hr.trans_lt (mul_lt_mul_of_pos_left hj hp)⟩

theorem energy_witnesses
    {G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (November.source G)} {run : Construction (November.source G)}
    (hr : run.Realizes B) :
    ∃ b : ℕ → ℝ, Boundary run.family.haar b ∧
      ∀ a c : ℝ, 2 * wilsonOneLoop B * Real.log 2 < c → c < a →
        ∀ᶠ n : ℕ in atTop, (1-c/a)*n <
          (((range n).filter (Surge run.family.haar b a)).card:ℝ) := by
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  obtain ⟨b,hb,he⟩ := profile hr
  obtain ⟨W,_⟩ := hr.2
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hw := W.positive
  exact ⟨b,hb,fun _ _ hc ha => hb.many he hc ((lt_trans (by positivity) hc).trans ha)⟩

end Flow
