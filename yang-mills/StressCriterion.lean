import November
import Moments

/-!
One physical hierarchy, one token and one spectral measure. All results here
are conditional on the specified public construction. StressGap.lean derives the moment and smearing
properties from the phase data. The finite Wilson bound remains open.
-/
noncomputable section
namespace WilsonPair
open YangMills YangMills.Wilson

variable {g : GaugeGroup} {C : WilsonFamily g}

def density (T : Hierarchy C) : T.Tag := ⟨4, T.stress timeAxis timeAxis⟩

def energyVector (T : Hierarchy C) (f : YangMills.TestFunction) : T.H.carrier :=
  (T.theory.fields.field (T.toLabel 4 (T.stress timeAxis timeAxis)) f T.theory.fields.vacuum).1

/-- The threshold below concerns just the indicated smeared energy-density
vector. Establishing the threshold on the entire Hilbert space takes a further
argument proved in ThresholdGap.lean. -/
structure StressTest (o : ℕ → ℕ) (T : Hierarchy C) (v : C.Token) : Prop where
  projects : T.project v = density T
  reflection : Reflected C v
  measured : ∀ j, Ordered (fun k N => diff (fun n => raw C v n (o k) N) j)
    (diff (sample T none (density T)) j)
  polynomial : Moments T (density T) → ∀ n : ℕ,
    (((n : ℝ) + 1) * (n + 2) / 2) * (diff (sample T none (density T)) n).re ≤
      (sample T none (density T) 0).re
  threshold : Moments T (density T) → ∀ (m K : ℝ), FiniteBound C o v m K →
    ∀ f : YangMills.TestFunction,
      Dominated (T.theory.energyMomentum.diagonal (energyVector T f)) (D T (density T) T.selected) →
      T.theory.energyMomentum.projection (Spectral.band m) (energyVector T f) = 0

theorem test {B : Maxwell.Reference g} {lattice : WilsonData B C} {values : PeriodPointTable C}
    {o : ℕ → ℕ} {T : Hierarchy C} (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) : ∃ v : C.Token, StressTest o T v := by
  obtain ⟨v, hv, href⟩ := reflected_energy hc
  change T.project v = density T at hv
  refine ⟨v, hv, href, ?_, fun h => h.bound hc.reconstruction, ?_⟩
  · intro j
    rw [← hv]
    have h := point hf ho hc v
    exact ((h j).sub (h (j+1))).sub ((h (j+1)).sub (h (j+2)))
  · intro hm m K hw f hd
    have hn := no_low_weight hf ho hc hv hm.shape hw T.selected _ hd
    exact (Spectral.proj_iff (November.energy T.theory.energyMomentum) (energyVector T f)
      (Spectral.band_meas m)).mpr hn

/-- No spectral lower bound or correlation estimate is needed to extract this test. -/
theorem same_theory (pub : November.Published)
    (g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup) (hg : g.IsSimple) :
    ∃ (C : WilsonFamily (November.source g)) (o : ℕ → ℕ) (T : Hierarchy C) (v : C.Token),
      November.Continuum o (November.hierarchy T) ∧ StressTest o T v := by
  obtain ⟨B, run, hr⟩ := pub (November.source g) hg
  have h := November.refine_run hr id strictMono_id
  obtain ⟨_, lattice, values, hf, hc⟩ := hr
  obtain ⟨v, ht⟩ := test hf h.increasing (hc id strictMono_id)
  exact ⟨_, _, _, v, h, ht⟩

end WilsonPair
