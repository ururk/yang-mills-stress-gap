import Obstruction
import JointSupport
import ProductWard
import ShiftDerivative
import ChargeWindow

/-! A joint spectral exclusion forces the spatially integrated commutator
to vanish. The Ward identity then excludes the entire low-energy subspace. -/

noncomputable section
namespace StressGap
open YangMills MeasureTheory Metric

theorem LightCone.compact_slice {K : ℝ × Space → ℂ} (h : LightCone K) (s : ℝ) :
    HasCompactSupport (fun x : Space => K (s,x)) := by
  obtain ⟨r, _, hs⟩ := h.support
  apply (isCompact_closedBall (0 : Space) (|s| + r)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt (fun hn => hx (hs s x hn))

theorem causal_charge {K : ℝ × Space → ℂ} {μ : ℝ} (hμ : 0 < μ)
    (h : LightCone K) (hs : JointSupport K μ (scale μ))
    {c : ℂ} (he : ∀ s : ℝ, (∫ x, K (s,x)) = c) : c = 0 :=
  obstruction hμ h (hs.supported h) he

variable {H : HilbertSpace} {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem ward_scalar (hr : T.Reconstructed) {A : WightmanTheory H T.labels}
    (ha : A.Axioms) (hl : FixedLabels A) (W : Reconstruction.ContinuedStress T A)
    {f : YangMills.TestFunction} (hf : HasCompactSupport ⇑f) (havg : AdmitsSpatialAverage f)
    (ψ : H.carrier) (w : Word T.labels) (hw : Local w) (s : ℝ) :
    HasDerivAt (orbit A ψ w)
      (Complex.I * ∫ x, signal A ψ w (energyLabel T) f (s,x)) 0 := by
  have hc := signal_causal A ha ψ w hw (energyLabel T) f hf
  obtain ⟨X,hX,hcov⟩ := common_region hw
  obtain ⟨q,hq,eq⟩ := havg X hX s (commCLM A ha.w1 ψ w (energyLabel T))
    (hc.compact_slice s)
  change (∫ x, signal A ψ w (energyLabel T) f (s,x)) =
    comm A ψ w (energyLabel T) q at eq
  rw [eq]
  have hv := ward_product hr ha hl W hq w hcov
  have hv' := (hasDerivAt_const (0:ℝ) ψ).inner ℂ hv
  simp only [inner_zero_left, add_zero, chargeVector, Submodule.coe_smul_of_tower,
    Submodule.coe_sub, inner_smul_right] at hv'
  exact hv'

theorem gap_of_support (hr : T.Reconstructed) {A : WightmanTheory H T.labels}
    (ha : A.Axioms) (hl : FixedLabels A) (W : Reconstruction.ContinuedStress T A)
    {f : YangMills.TestFunction} (hf : HasCompactSupport ⇑f) (havg : AdmitsSpatialAverage f)
    {μ : ℝ} (hμ : 0 < μ)
    (hs : ∀ ψ w, Local w → JointSupport
      (signal A (low A (scale μ / 2) ψ) w (energyLabel T) f) μ (scale μ)) :
    low A (scale μ / 2) = 0 := by
  apply low_zero_at_origin A ha hl
  intro ψ w hw
  have hd := ward_scalar hr ha hl W hf havg (low A (scale μ / 2) ψ) w hw
  have hc := signal_causal A ha (low A (scale μ / 2) ψ)
    w hw (energyLabel T) f hf
  have hz := causal_charge
    (c := ∫ x, signal A (low A (scale μ / 2) ψ) w (energyLabel T) f (0,x))
    hμ hc (hs ψ w hw) (fun s =>
    mul_left_cancel₀ Complex.I_ne_zero ((hd s).unique (hd 0)))
  simpa only [hz, mul_zero] using hd 0

end StressGap
