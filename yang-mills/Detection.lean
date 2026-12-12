import Spectral

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology InnerProductSpace

noncomputable section
namespace Spectral
variable {H : HilbertSpace} {L : FieldLabels}

/-- Test all strictly positive energies and a decreasing sequence of low bands. -/
def regions : ℕ → Set Spacetime
  | 0 => positive
  | n + 1 => band (1 / ((n : ℝ) + 1))

def detects (E : EnergyMomentumMeasure H) (v : H.carrier) : Prop :=
  ∀ n, E.projection (regions n) ≠ 0 → E.projection (regions n) v ≠ 0

def passes (E : EnergyMomentumMeasure H) (v : H.carrier) : Prop :=
  E.diagonal v positive ≠ 0 ∧ sparseDecay (E.diagonal v)

/-- Almost every state in the sense of Baire category simultaneously detects
all nonzero members of an arbitrary countable family of projections. -/
theorem generic_detection (E : EnergyMomentumMeasure H) (s : ℕ → Set Spacetime) :
    ∀ᶠ v in residual H.carrier, ∀ n, E.projection (s n) ≠ 0 → E.projection (s n) v ≠ 0 := by
  apply eventually_countable_forall.mpr
  intro n
  by_cases h : E.projection (s n) = 0
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  let P := E.projection (s n)
  have hd : Dense (LinearMap.ker P.toLinearMap : Set H.carrier)ᶜ := by
    apply interior_eq_empty_iff_dense_compl.mp
    by_contra hn
    have ht := (LinearMap.ker P.toLinearMap).eq_top_of_nonempty_interior'
      (Set.nonempty_iff_ne_empty.mpr hn)
    exact h (ContinuousLinearMap.ext fun x => (Submodule.eq_top_iff'.mp ht x :
      x ∈ LinearMap.ker P.toLinearMap))
  filter_upwards [residual_of_dense_open P.isClosed_ker.isOpen_compl hd] with v hv
  exact fun _ => hv

theorem gap_iff_detecting_state (T : WightmanTheory H L) (v : H.carrier)
    (hv : detects T.energyMomentum v) :
    PositiveFiniteMassGap T ↔ passes T.energyMomentum v := by
  let E := T.energyMomentum
  constructor
  · rintro ⟨b, c, hb, hc, hz, hn⟩
    have hp := (finite_cutoff E).mp ⟨c, hc, hn⟩
    have hm := (proj_iff E v (band_meas b)).mp (by
      exact DFunLike.congr_fun hz v)
    refine ⟨mt (proj_iff E v positive_meas).mpr (hv 0 hp), b, hb, (E.diagonal v).real positive, ?_⟩
    exact ((eventually_ge_atTop (0 : ℝ)).mono fun t ht =>
      weighted_upper (E.diagonal v) b hm t ht).frequently
  · rintro ⟨he, b, hb, M, hM⟩
    have hp : E.projection positive ≠ 0 := by
      intro hz
      exact he ((proj_iff E v positive_meas).mp (by rw [hz]; rfl))
    obtain ⟨c, hc, hn⟩ := (finite_cutoff E).mpr hp
    obtain ⟨n, ha⟩ := exists_nat_one_div_lt hb
    refine ⟨1 / ((n : ℝ) + 1), c, by positivity, hc, ?_, hn⟩
    by_contra hz
    exact hv (n+1) hz ((proj_iff E v (band_meas _)).mpr (band_null _ hM ha))

theorem gap_iff_residual (T : WightmanTheory H L) :
    PositiveFiniteMassGap T ↔ {v | passes T.energyMomentum v} ∈ residual H.carrier := by
  have hd := generic_detection T.energyMomentum regions
  constructor
  · intro h
    exact hd.mono fun v hv => (gap_iff_detecting_state T v hv).mp h
  · intro h
    have hdet : {v | detects T.energyMomentum v} ∈ residual H.carrier := hd
    obtain ⟨v, hv, hpass⟩ := (dense_of_mem_residual (inter_mem hdet h)).nonempty
    exact (gap_iff_detecting_state T v hv).mpr hpass

theorem gap_iff_sparse (T : WightmanTheory H L) :
    PositiveFiniteMassGap T ↔ ¬ IsMeagre {v | passes T.energyMomentum v} := by
  constructor
  · exact fun h => not_isMeagre_of_mem_residual ((gap_iff_residual T).mp h)
  · intro h
    by_contra hn
    apply h
    exact (generic_detection T.energyMomentum regions).mono fun v hv =>
      mt (gap_iff_detecting_state T v hv).mpr hn

end Spectral
