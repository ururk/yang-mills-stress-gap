import CountResponse
import CountSample
import CountSampleFour
import CountContrastFour
import CountMeasured

/-! Mesh and volume limits for the two-step time curvature of a spatial
difference. The fourth moment is needed only at fixed physical offsets. -/
noncomputable section
namespace Count
open Thermal WilsonPair YangMills YangMills.Wilson Filter
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ}

def track (C : WilsonFamily g) (v : C.Token) (N p : ℕ) :=
  pairDiff C v N p 0 (hop C N p) 0 (hop C N p)

def samples (T : Hierarchy C) (j : ℕ) :=
  (response T none 2 (2*j-1)).re

theorem track_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun z : ℕ × ℕ => track C v z.2 (o z.1) n) (atTop.curry atTop)
      (𝓝 (samples T n)) := by
  have hp (x y) := spatial_limit hf ho hc hv x y hn
  have hu := ((hp false false).sub (hp false true)).sub ((hp true false).sub (hp true true))
  simpa only [track,pairDiff, Bool.false_eq_true, if_false, if_true, samples,response,point,
    Complex.sub_re] using hu

theorem curvature_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun z : ℕ × ℕ => curvature (track C v z.2 (o z.1)) n) (atTop.curry atTop)
      (𝓝 (curvature (samples T) n)) := by
  have h₁ := track_limit hf ho hc hv hn
  have h₂ := track_limit hf ho hc hv (n:=n+1) (by omega)
  have h₃ := track_limit hf ho hc hv (n:=n+2) (by omega)
  exact (h₁.sub h₂).sub (h₂.sub h₃)

theorem samples_lower (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    {n : ℕ} (hn : 1 ≤ n) : second T none 2 (2*n-1) ≤ curvature (samples T) n := by
  have h₁ := second_nonneg hr P 2 (2*n)
  have h₂ := second_nonneg hr P 2 (2*n+1)
  simp only [samples,curvature,second,diff,Complex.sub_re,
    show 2*n-1+1 = 2*n by omega,show 2*n-1+2 = 2*n+1 by omega,
    show 2*(n+1)-1 = 2*n+1 by omega,show 2*(n+2)-1 = 2*n+1+2 by omega,
    show 2*n+2 = 2*n+1+1 by omega] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

def Success (C : WilsonFamily g) (v : C.Token) (q : ℝ) (err : ℕ → ℝ) (N p : ℕ) : Prop :=
  let H := (C.period p).val/2
  ∀ n : ℕ, 1 ≤ n → 2*(n+2) ≤ H →
    curvature (track C v N p) n ≤ 2 * q^(n-1) * track C v N p 1 +
      err H * (fourthDiff C v N p 0 (hop C N p) + 2)

end Count
