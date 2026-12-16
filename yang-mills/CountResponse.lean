import CountWave
import CountRegular
import CommonGap

/-! A positive threshold for the spatial difference of the energy
density implies a gap on the full Hilbert space in every phase. -/
noncomputable section
namespace Count
open YangMills YangMills.Reconstruction WilsonPair MeasureTheory Filter
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem separated_offset (r s : ℝ) (j : ℕ) : pair j + offset r s ∈ separated 2 := by
  intro a b h
  exact (offset_order r s j).injective (congrArg YangMills.time h)

theorem response_cont (hr : T.Reconstructed) (r : ℝ) (j : ℕ) :
    Continuous (fun i => response T (some i) r j) := by
  have h (x y : ℝ) : Continuous (fun i => point T (some i) x y j) :=
    hr.characterContinuity (fun _ : Fin 2 => density T) _ (separated_offset x y j)
  exact ((h 0 0).sub (h 0 r)).sub ((h r 0).sub (h r r))

theorem response_mix (hr : T.Reconstructed) (r : ℝ) (j : ℕ) :
    (∫ i, response T (some i) r j ∂T.phaseMeasure) = response T none r j := by
  let _ := hr.normalized
  have hi (x y : ℝ) : Integrable (fun i => point T (some i) x y j) T.phaseMeasure :=
    (hr.characterContinuity (fun _ : Fin 2 => density T) _ (separated_offset x y j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (x y : ℝ) : (∫ i, point T (some i) x y j ∂T.phaseMeasure) = point T none x y j :=
    hr.mixture (fun _ : Fin 2 => density T) _ (separated_offset x y j)
  have hd (x : ℝ) : Integrable (fun i => point T (some i) x 0 j -
      point T (some i) x r j) T.phaseMeasure := (hi x 0).sub (hi x r)
  unfold response
  rw [integral_sub (hd 0) (hd r),
    integral_sub (hi 0 0) (hi 0 r), integral_sub (hi r 0) (hi r r), he,he,he,he]

theorem second_mix (hr : T.Reconstructed) (r : ℝ) (j : ℕ) :
    (∫ i, second T (some i) r j ∂T.phaseMeasure) = second T none r j := by
  let _ := hr.normalized
  have hi (k) := (response_cont hr r k).integrable_of_hasCompactSupport
    (μ:=T.phaseMeasure) (HasCompactSupport.of_compactSpace _)
  unfold second diff
  refine (integral_re (((hi j).sub (hi (j+1))).sub ((hi (j+1)).sub (hi (j+2))))).trans ?_
  rw [integral_sub' ((hi j).sub (hi (j+1))) ((hi (j+1)).sub (hi (j+2))),
    integral_sub' (hi j) (hi (j+1)),integral_sub' (hi (j+1)) (hi (j+2)),response_mix hr,
    response_mix hr,response_mix hr]
  rfl

theorem second_shape (P : Phases T) (r : ℝ) :
    let d := fun i j => second T (some i) r j
    (∀ i j, 0 ≤ d i j) ∧ (∀ i j, d i (j+1) ≤ d i j) ∧
      (∀ i j, d i (j+1) ^ 2 ≤ d i j * d i (j+2)) :=
  regular (fun i => response T (some i) r) (fun i => ⟨_, difference_laplace P i r⟩)

theorem second_nonneg (hr : T.Reconstructed) (P : Phases T) (r : ℝ) (j : ℕ) :
    0 ≤ second T none r j := by
  rw [← second_mix hr]
  exact integral_nonneg fun i => (second_shape P r).1 i j

theorem response_gap (hr : T.Reconstructed) (P : Phases T) {r m K : ℝ}
    (hp : 0 < r) (hm : 0 < m)
    (hw : ∃ᶠ j : ℕ in atTop, second T none r j ≤ K * Real.exp (-m * (j:ℝ))) :
    CommonGap P (StressGap.width m) := by
  let _ := hr.normalized
  let _ := hr.fullSupport
  have hct (j) : Continuous (fun i => second T (some i) r j) :=
    Complex.continuous_re.comp (((response_cont hr r j).sub (response_cont hr r (j+1))).sub
      ((response_cont hr r (j+1)).sub (response_cont hr r (j+2))))
  obtain ⟨h₁,h₂,h₃⟩ := second_shape P r
  have h := PhaseDecay.phase_decay T.phaseMeasure (fun i => second T (some i) r) hct h₁ h₂ h₃
    (m:=m) (C:=K) (hw.mono fun j hj => (second_mix hr r j).trans_le hj)
  intro i
  let A := (P.phaseTheory i).2
  have ha := (P.source i).axioms.w0
  obtain ⟨f,σ,hf,havg,hσ,hs⟩ := phase_smear P i
  have hu := ((step A (xAt r)).continuous.tendsto _).comp hs
  simp only [Function.comp_def,A,← step_average] at hu
  have hd := dominated_of_averages (A:=A) ha _ (difference_laplace P i r) σ hu
  have hv := (Spectral.proj_iff (November.energy A.energyMomentum) _
    (Spectral.band_meas m)).mpr (no_band _ (h i) _ hd)
  exact StressGap.gap_of_threshold hr (P.source i).axioms (P.source i).translations
    (P.continuedStress i) hf havg hm (recover ha hp m _ hv)

end Count
