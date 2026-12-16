import BondProjection
import BondRunning

/-! Consequences of a uniform lower bound on the odd projection.
The same obstruction applies to arbitrary finite signed sums, even
when the number of terms and their cuts vary with the lattice. -/
noncomputable section
namespace Chess
open Slice Bond MeasureTheory Filter YangMills YangMills.Wilson
open scoped WilsonCut Topology

variable {g : GaugeGroup}

def Lower (μ : Measure g.image) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ (h : ℕ+) (i : Fin 4), 1 - ε ≤ cost μ β h i

section
variable (μ : Measure g.image) [IsProbabilityMeasure μ]

theorem cost_le_one (β : ℝ) (h : ℕ+) (i : Fin 4) : cost μ β h i ≤ 1 := by
  let u : Empty → Twins g (shape h i) → ℝ := fun _ _ => 0
  have hu : ∀ j, Piecewise h (u j) := fun j => nomatch j
  have hz : (fun z => ∑ j, u j z) = fun _ => 0 := by funext z; simp
  have he := optimal μ β h hu
  rw [hz,empty_error] at he
  exact he

theorem connection_le_one (β : ℝ) (h : ℕ+) (i : Fin 4) (hb : 0 ≤ β) :
    connection μ β h i ≤ 1 := by
  apply pointwise μ β
  intro z
  rw [one_mul,abs_of_nonneg (sub_nonneg.mpr (separated_le hb h z))]
  exact sub_le_self _ (Finset.sum_nonneg fun s _ => term_nonneg hb s z)

end

variable {μ : Measure g.image}

/-- Every threshold strictly below one fails simultaneously at all sizes. -/
theorem above (hL : Lower μ) {c : ℝ} (hc : c < 1) :
    ∀ᶠ β : ℝ in atTop, ∀ h i, c < cost μ β h i := by
  filter_upwards [hL ((1-c)/2) (by linarith)] with β hb h i
  exact lt_of_lt_of_le (by linarith) (hb h i)

section
variable [IsProbabilityMeasure μ]

theorem uniform (hL : Lower μ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ h i,
      1 - ε < cost μ β h i ∧ cost μ β h i ≤ connection μ β h i ∧ connection μ β h i ≤ 1 := by
  filter_upwards [above hL (show 1 - ε < 1 by linarith), eventually_ge_atTop 0] with β hb hβ h i
  exact ⟨hb h i,cost_le μ β h i,connection_le_one μ β h i hβ⟩

theorem signed (hL : Lower μ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ (h : ℕ+) (i : Fin 4)
      {I : Type} [Fintype I] {u : I → Twins g (shape h i) → ℝ},
      (∀ j, Piecewise h (u j)) → 1 - ε ≤ error μ β (fun z => ∑ j, u j z) := by
  filter_upwards [hL ε he] with β hb h i I _ u hu
  exact (hb h i).trans (optimal μ β h hu)

theorem no_approx (hL : Lower μ) :
    ∀ᶠ β : ℝ in atTop, ∀ h i, ¬ Approx μ β h i := by
  filter_upwards [above hL (show (1:ℝ)/60001 < 1 by norm_num)] with β hb h i ha
  exact (hb h i).not_ge ((approx_iff μ β h i).mp ha)

variable {Y : Type*} {L : Filter Y} {β : Y → ℝ}

theorem cost_limit (hL : Lower μ) (hβ : Tendsto β L atTop) (h : Y → ℕ+) (i : Y → Fin 4) :
    Tendsto (fun y => cost μ (β y) (h y) (i y)) L (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hβ.eventually (above hL ha)] with y hy
    exact hy (h y) (i y)
  · intro a ha
    exact Eventually.of_forall fun y => (cost_le_one μ _ _ _).trans_lt ha

theorem connection_limit (hL : Lower μ) (hβ : Tendsto β L atTop) (h : Y → ℕ+) (i : Y → Fin 4) :
    Tendsto (fun y => connection μ (β y) (h y) (i y)) L (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hβ.eventually (above hL ha)] with y hy
    exact (hy (h y) (i y)).trans_le (cost_le μ _ _ _)
  · intro a ha
    filter_upwards [hβ.eventually (eventually_ge_atTop 0)] with y hy
    exact (connection_le_one μ _ _ _ hy).trans_lt ha

end

variable {B : Maxwell.Reference g} {C : WilsonFamily g}

theorem running (W : WilsonData B C) (hL : Lower C.haar) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p (h : ℕ+) (i : Fin 4)
      {I : Type} [Fintype I] {u : I → Twins g (shape h i) → ℝ},
      (∀ j, Piecewise h (u j)) → 1 - ε ≤ error C.haar (C.beta N p) (fun z => ∑ j, u j z) := by
  let _ := C.probability
  obtain ⟨b,hb⟩ := eventually_atTop.mp (signed hL he)
  filter_upwards [Orbit.late_beta W b] with N hn p
  exact hb _ (hn p)

theorem no_test (W : WilsonData B C) (hL : Lower C.haar) : ¬ Bond.Test C := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (above hL (show (1:ℝ)/60001 < 1 by norm_num))
  rintro ⟨_,_,hp⟩
  obtain ⟨p,hp⟩ := hp.exists
  obtain ⟨N,⟨h,_,hh⟩,hN⟩ := (hp.and_eventually (Orbit.late_beta W b)).exists
  exact (hb _ (hN p) h 0).not_ge (hh 0)

theorem no_window (W : WilsonData B C) (hL : Lower C.haar) : ¬ Bond.Window C :=
  fun hw => no_test W hL ((test_iff C).mpr hw)

end Chess
