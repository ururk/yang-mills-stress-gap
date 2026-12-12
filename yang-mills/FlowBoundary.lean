import FlowStep
import FlowCalendar
import ScaleWindow

/-! The first hitting coupling at every integer half side is finite on a
realized trajectory. The envelope is for all large lattice sizes, including
those lying between consecutive mesh denominators. -/
noncomputable section
namespace Flow
open YangMills YangMills.Wilson MeasureTheory Filter

variable {g : GaugeGroup} {μ : Measure g.image}

def Boundary (μ : Measure g.image) (b : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 2 ≤ t → 0 < b t ∧ Physical.drop μ (b t) t = 1/1000 ∧
    ∀ β ∈ Set.Ico 0 (b t), Physical.drop μ β t < 1/1000

theorem Boundary.unique {b u : ℕ → ℝ} (hb : Boundary μ b) (hu : Boundary μ u)
    {t : ℕ} (ht : 2 ≤ t) : b t = u t := by
  obtain ⟨hp,he,hf⟩ := hb t ht
  obtain ⟨hp',he',hf'⟩ := hu t ht
  exact le_antisymm (le_of_not_gt fun h => he'.not_lt (hf _ ⟨hp'.le,h⟩))
    (le_of_not_gt fun h => he.not_lt (hf' _ ⟨hp.le,h⟩))

theorem Boundary.before {b : ℕ → ℝ} (hb : Boundary μ b) {t : ℕ} (ht : 2 ≤ t) :
    Passes μ t (b t) := by
  rintro β ⟨hl,hu⟩
  rcases hu.eq_or_lt with rfl|hlt
  · exact (hb t ht).2.1.le
  exact ((hb t ht).2.2 _ ⟨hl,hlt⟩).le

variable [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem Boundary.doubling {b : ℕ → ℝ} (hb : Boundary μ b) {t : ℕ} (ht : 2 ≤ t) :
    b t < b (2*t) := by
  by_contra! h
  obtain ⟨hp,he,_⟩ := hb (2*t) (by omega)
  have hl := improve μ ht (hb.before ht _ ⟨hp.le,h⟩)
  linarith

theorem Boundary.surge {b : ℕ → ℝ} (hb : Boundary μ b) {t : ℕ} (ht : 2 ≤ t) :
    ∃ β ∈ Set.Ioo (b t) (b (2*t)), Band μ (2*t) β ∧
      13/25000 ≤ response μ (2*t) β * (b (2*t) - b t) := by
  obtain ⟨hp,he,_⟩ := hb t ht
  have ht' : 2 ≤ 2*t := by omega
  obtain ⟨_,h2,h2'⟩ := hb (2*t) ht'
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := spike (f:=fun y => Physical.drop μ y (2*t))
    (hb.doubling ht) (improve μ ht he.le) h2 (fun y hy => h2' y ⟨hp.le.trans hy.1,hy.2⟩)
    (derivative μ ht')
  exact ⟨x,hx,⟨h₁,h₂⟩,h₃⟩

section
variable {G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (November.source G)} {run : Construction (November.source G)}

theorem profile (hr : run.Realizes B) :
    ∃ b : ℕ → ℝ, Boundary run.family.haar b ∧ Envelope b (2 * wilsonOneLoop B) := by
  let C := run.family
  let _ := C.invariantHaar
  let _ := C.probability
  obtain ⟨a,ha,h⟩ := Physical.no_early_test hr
  obtain ⟨p,hp⟩ := h.exists
  obtain ⟨M,hM⟩ := eventually_atTop.1 hp
  obtain ⟨T,W,_⟩ := hr
  have huge (c : ℝ) (hc : 2 * wilsonOneLoop B < c) :=
    calendar T W p ha hc M
  have exceeds (t : ℕ) (ht : 2 ≤ t) :
      ∃ β : ℝ, 0 < β ∧ 1/1000 < Physical.drop C.haar β t := by
    obtain ⟨n,⟨N,hN,hL,hb,_⟩,hh⟩ := ((huge _ (lt_add_one (2 * wilsonOneLoop B))).and
      (eventually_ge_atTop t)).exists
    exact ⟨_,hb,lt_of_not_ge fun h' => hM N hN ⟨t,ht,(Nat.cast_le.mpr hh).trans hL,h'⟩⟩
  have hits (t : ℕ) : ∃ z : ℝ, 2 ≤ t →
      0 < z ∧ Physical.drop C.haar z t = 1/1000 ∧
      ∀ β ∈ Set.Ico 0 z, Physical.drop C.haar β t < 1/1000 := by
    by_cases ht : 2 ≤ t
    · obtain ⟨z,hz⟩ := first_hit (continuous_drop C.haar ht) (zero C.haar t) (exceeds t ht)
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h' => (ht h').elim⟩
  choose b hb using hits
  refine ⟨b,hb,fun c hc => ?_⟩
  filter_upwards [huge c hc,eventually_ge_atTop 2] with t hu ht
  obtain ⟨N,hN,hL,hp',hU⟩ := hu
  apply lt_of_le_of_lt _ hU
  exact le_of_not_gt fun hn => hM N hN ⟨t,ht,hL,((hb t ht).2.2 _ ⟨hp'.le,hn⟩).le⟩

end
end Flow
