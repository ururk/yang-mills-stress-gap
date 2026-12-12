import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology

namespace Spectral

/-- In a translation window the derivative vanishes near each collision.
No bound on the singularity of the stress correlation itself is required. -/
theorem ward_integrable {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (h : T.Reconstructed) (s : Option T.Character)
    (stress : Axis → Axis → T.Field 4) {n : ℕ} (fields : Fin (n+1) → T.Tag)
    (x : Points (n+1)) (hx : x ∈ WilsonFamily.separated (n+1))
    (χ : Spacetime → ℝ) (hχ : TranslationWindow x χ) (a b : Axis) :
    Integrable (fun y : Spacetime => ((Maxwell.partialD a χ y : ℝ) : ℂ) *
      stressCorrelation T s stress fields x a b y) := by
  have hflat (i : Fin (n+1)) : ∃ c : ℝ, χ =ᶠ[𝓝 (x i)] (fun _ => c) := by
    cases i using Fin.cases with
    | zero => exact ⟨1, hχ.2.2.1⟩
    | succ j => exact ⟨0, notMem_tsupport_iff_eventuallyEq.mp (hχ.2.2.2 j)⟩
  let ins : Spacetime → Points (n+2) := fun y => WithLp.toLp 2 (Fin.cons y x.ofLp)
  have hins : Continuous ins := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact continuous_id
    | succ i => simpa only [Fin.cons_succ] using
        (continuous_const : Continuous (fun _ : Spacetime => x i))
  apply Continuous.integrable_of_hasCompactSupport
  · refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ Set.range x.ofLp
    · obtain ⟨i, rfl⟩ := hy
      obtain ⟨c, hc⟩ := hflat i
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hc.eventuallyEq_nhds] with z hz
      have hd : fderiv ℝ χ z = 0 := by rw [hz.fderiv_eq]; simp
      simp [Maxwell.partialD, hd]
    · have hsep : ins y ∈ WilsonFamily.separated (n+2) :=
        Fin.cons_injective_of_injective hy hx
      have hcont := (h.smooth s (Fin.cons ⟨4, stress a b⟩ fields)).continuousOn.continuousAt
        ((WilsonFamily.separated (n+2)).isOpen.mem_nhds hsep)
      have hd : Continuous (Maxwell.partialD a χ) :=
        (hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (Complex.continuous_ofReal.comp hd).continuousAt.mul
        (hcont.comp hins.continuousAt)
  · apply hχ.2.1.mono'
    intro y hy
    by_contra hym
    apply hy
    simp [Maxwell.partialD, fderiv_of_notMem_tsupport ℝ hym]

end Spectral
