import ChargeGap
import CommSpectrum

/-! The threshold of one smeared local generator of time translations
implies a lower gap on the entire Hilbert space. -/
noncomputable section
namespace StressGap
open YangMills

variable {H : HilbertSpace} {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

def width (m : ℝ) := m / (6 * Real.cosh 10)

lemma width_pos {m : ℝ} (hm : 0 < m) : 0 < width m :=
  div_pos hm (mul_pos (by norm_num) (Real.cosh_pos _))

/-- This implication is independent of the tube and of the Wilson estimate.
It needs a single compact test whose translates can be spatially integrated
to the localized charge, and a threshold only for its vacuum vector. -/
theorem gap_of_threshold (hr : T.Reconstructed) {A : WightmanTheory H T.labels}
    (ha : A.Axioms) (hl : FixedLabels A) (W : Reconstruction.ContinuedStress T A)
    {f : YangMills.TestFunction} (hf : HasCompactSupport ⇑f) (havg : AdmitsSpatialAverage f)
    {m : ℝ} (hm : 0 < m)
    (hv : low A m (A.fields.field (energyLabel T) f A.fields.vacuum).val = 0) :
    A.energyMomentum.projection (Spectral.band (width m)) = 0 := by
  have hμ : 0 < m / 3 := by positivity
  have hw : width m = scale (m / 3) / 2 := by unfold width scale; ring
  rw [hw]
  apply gap_of_support hr ha hl W hf havg hμ
  exact signal_spectrum A ha hl (energyLabel T) f hf (scale_pos hμ)
    (by rw [show 3 * (m / 3) = m by ring]; exact hv)

end StressGap
