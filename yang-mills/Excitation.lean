import Spectral

/-! Positive-energy spectral weight from a nonzero centered trace.
The argument uses the selected theory only. -/

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set

namespace Spectral

lemma cone_meas : MeasurableSet forwardCone := by
  have hs : Continuous spatial :=
    (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
      (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)
  exact measurableSet_le hs.norm.measurable ct.measurable

lemma cone_at_zero {p : Spacetime} (hc : p ∈ forwardCone) (hz : p ∉ positive) : p = 0 := by
  have ht : time p ≤ 0 := le_of_not_gt hz
  have h0 : time p = 0 := le_antisymm ht ((norm_nonneg (spatial p)).trans hc)
  have hs : spatial p = 0 := norm_le_zero_iff.mp (le_trans hc ht)
  ext i
  cases i using Fin.lastCases with
  | last => exact h0
  | cast j => exact congrArg (fun x : Space => x j) hs

/-- Without positive spectral weight every state is translation invariant and
therefore belongs to the vacuum line. -/
theorem vacuum_line {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (h : T.W0) (hz : T.energyMomentum.projection positive = 0) (v : H.carrier) :
    ∃ c : ℂ, c • T.fields.vacuum.1 = v := by
  apply h.uniqueVacuum
  intro x
  let μ := T.energyMomentum.diagonal v
  have hc : ∀ᵐ p ∂μ, p ∈ forwardCone := by
    apply ae_iff.mpr
    exact (proj_iff T.energyMomentum v cone_meas.compl).mp
      (DFunLike.congr_fun h.positiveEnergy v)
  have he : ∀ᵐ p ∂μ, p ∉ positive := by
    have hμ : μ positive = 0 :=
      (proj_iff T.energyMomentum v positive_meas).mp (DFunLike.congr_fun hz v)
    exact ae_iff.mpr (by simpa using hμ)
  have hcst : charFun μ x = charFun μ 0 := by
    apply integral_congr_ae
    filter_upwards [hc, he] with p hcp hep
    rw [cone_at_zero hcp hep]
    simp
  have hi : inner ℂ v (T.translations.operator x v) = inner ℂ v v := by
    rw [← h.spectralRepresentation, show charFun (T.energyMomentum.diagonal v) x = _ from hcst,
      h.spectralRepresentation, T.translations.identity, ContinuousLinearMap.id_apply]
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜 := ℂ), hi, inner_self_eq_norm_sq, T.translations.unitary]
  ring

theorem excited_of_trace {g : GaugeGroup} {C : WilsonFamily g} {o : ℕ → ℕ}
    (T : Hierarchy C) (h : T.Properties o) (hne : T.centeredTrace ≠ 0) :
    T.theory.energyMomentum.projection positive ≠ 0 := by
  intro hz
  have hline := vacuum_line T.theory h.reconstruction.wightman.w0 hz
  have hlabel : T.toLabel 4 T.centeredTrace ≠ 0 := by
    rw [← map_zero (T.toLabel 4)]
    exact (h.reconstruction.injective 4).ne hne
  obtain ⟨f, hf⟩ := h.reconstruction.faithful _ hlabel
  let A := T.theory.fields.field (T.toLabel 4 T.centeredTrace) f
  let Ω := T.theory.fields.vacuum
  have hΩ : A Ω = 0 := by
    apply Subtype.ext
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    obtain ⟨c, hc⟩ := hline (A Ω).1
    calc
      inner ℂ (A Ω).1 (A Ω).1 = inner ℂ (c • Ω.1) (A Ω).1 := by rw [hc]
      _ = 0 := by rw [inner_smul_left, show inner ℂ Ω.1 (A Ω).1 = 0 from h.nonfree.centered f,
        mul_zero]
  apply hf
  apply LinearMap.ext
  intro v
  obtain ⟨c, hc⟩ := hline v.val
  have hv : c • Ω = v := Subtype.ext hc
  change A v = 0
  rw [← hv, map_smul, hΩ, smul_zero]

end Spectral
