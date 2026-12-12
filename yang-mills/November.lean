import NovemberTrace
import Converse
import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2

/-!
The input is the statement of YangMills.jointExistence at c1bb5a5566b2bad9d593980d470439f815895317.
Only the public definitions are imported. No construction or gap axiom is added.
-/
noncomputable section
namespace November
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open OMA.S_wpc_yang_mills_existence_and_mass_gap
  (HasCurvatureFieldContent HasTranslationStressTensor PositiveFiniteMassGap)
open Spectral

def Published : Prop :=
  ∀ (g : YangMills.GaugeGroup), g.IsSimple →
    ∃ (free : YangMills.Maxwell.Reference g) (run : YangMills.Wilson.Construction g),
      run.Realizes free

/-- The OMA continuum conclusion plus a finite nonzero upper spectral witness. -/
structure Continuum {g : GaugeGroup} {C : WilsonFamily g} (o : ℕ → ℕ) (T : Hierarchy C) : Prop where
  regular : WilsonRegularity C
  increasing : StrictMono o
  properties : T.Properties o
  curvature : HasCurvatureFieldContent T
  stress : HasTranslationStressTensor T
  excited : ∃ c : ℝ, 0 < c ∧ T.theory.energyMomentum.projection (band c) ≠ 0

variable {g : GaugeGroup} {B : YangMills.Maxwell.Reference (source g)}

/-- No subsequence is changed, and all conclusions hold for the same witnesses. -/
theorem continuum {C : YangMills.WilsonFamily (source g)}
    {lattice : YangMills.Wilson.WilsonData B C}
    {values : YangMills.Wilson.PeriodPointTable C} {o : ℕ → ℕ} {T : YangMills.Hierarchy C}
    (ho : StrictMono o) (h : YangMills.Wilson.ContinuumLimit lattice values o T) :
    Continuum o (hierarchy T) := by
  have hp : (hierarchy T).Properties o :=
    ⟨h.smeared, reconstruct h.reconstruction, ope h.ope, trace h.trace⟩
  obtain ⟨X, _⟩ := h.ultraviolet
  obtain ⟨W⟩ := h.ward
  exact ⟨regular lattice.regular, ho, hp, curvature X, stress h.reconstruction h.trace W,
    (finite_cutoff _).mpr (excited_of_trace _ hp (trace_ne h.trace))⟩

theorem refine_run {run : YangMills.Wilson.Construction (source g)} (hr : run.Realizes B)
    (p : ℕ → ℕ) (hi : StrictMono p) :
    Continuum (p ∘ (run.refine p hi).indices) (hierarchy (run.refine p hi).hierarchy) := by
  obtain ⟨_, lattice, values, _, h⟩ := hr
  exact continuum (hi.comp (run.refine p hi).increasing) (h p hi)

theorem exists_excited (pub : Published) (g : GaugeGroup) (hg : g.IsSimple) :
    ∃ (C : WilsonFamily g) (o : ℕ → ℕ) (T : Hierarchy C), Continuum o T := by
  obtain ⟨B, run, hr⟩ := pub (source g) hg
  exact ⟨_, _, _, refine_run hr id strictMono_id⟩

theorem existence_step (pub : Published) :
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H1 := by
  intro g hg
  obtain ⟨C, o, T, h⟩ := exists_excited pub g hg
  exact ⟨C, h.regular, o, h.increasing, T, h.properties, h.curvature, h.stress⟩

theorem of_lower {C : WilsonFamily g} {o : ℕ → ℕ} {T : Hierarchy C} (h : Continuum o T)
    (low : ∃ d : ℝ, 0 < d ∧ T.theory.energyMomentum.projection (band d) = 0) :
    PositiveFiniteMassGap T.theory := by
  obtain ⟨c, hc, he⟩ := h.excited
  obtain ⟨d, hd, hz⟩ := low
  exact ⟨d, c, hd, hc, hz, he⟩

/-- Only one realization and one refinement per group need satisfy the lower bound. -/
theorem of_one_run
    (input : ∀ g : GaugeGroup, g.IsSimple →
      ∃ (B : YangMills.Maxwell.Reference (source g))
        (run : YangMills.Wilson.Construction (source g)), run.Realizes B ∧
      ∃ (p : ℕ → ℕ) (hi : StrictMono p) (d : ℝ), 0 < d ∧
        (run.refine p hi).hierarchy.theory.energyMomentum.projection (band d) = 0) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  intro g hg
  obtain ⟨B, run, hr, p, hi, d, hd, hz⟩ := input g hg
  have h := refine_run hr p hi
  exact ⟨_, h.regular, _, h.increasing, _, h.properties, h.curvature, h.stress,
    of_lower h ⟨d, hd, hz⟩⟩

theorem size (hg : g.IsSimple) : 1 ≤ g.n := by
  obtain ⟨X, _, Y, _, h⟩ := hg.1
  by_contra! h0
  have hn : g.n = 0 := by omega
  apply h
  rw [sub_eq_zero]
  have comm (n : ℕ) (hn : n = 0) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
      A * B = B * A := by
    subst n
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_comm]
  exact comm g.n hn X Y

/-- Exact connection with the two estimates in the previous reduction. -/
theorem of_estimates (pub : Published)
    (h1 : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.H1)
    (h2 : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.H2) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  intro g hg
  obtain ⟨C, o, T, h⟩ := exists_excited pub g hg
  obtain ⟨k, hk⟩ := lower_step_iff.mpr ⟨h1, h2⟩ g C o T (size hg) hg h.regular
    h.increasing h.properties h.curvature h.stress
  exact ⟨C, h.regular, o, h.increasing, T, h.properties, h.curvature, h.stress,
    of_lower h ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩⟩

end November
