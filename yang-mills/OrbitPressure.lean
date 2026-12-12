import OrbitTail
import OrbitHardGauge
import FlowStep

/-! Compare the pressure drops of two full Wilson cubes with those
obtained by keeping only the sublevel at inverse square root density. -/
noncomputable section
namespace Orbit
open MeasureTheory Filter
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) (β : ℝ)

def limited (x : Pressure.Box) :=
  Real.log (restrictZ μ (Rect.sizes 1 x) β (width β))

def sublevel (t : ℕ) := Pressure.test (limited μ β) t

def Fits : Prop :=
  (∀ l, 0 < restrictZ μ l β (width β)) ∧
    ∀ t, |Physical.drop μ β t - sublevel μ β t| ≤ 1/50000

variable [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem compare (hn : ∀ l, 0 ≤ Real.log (Rect.normalizer μ l β) -
    Real.log (restrictZ μ l β (width β)) ∧
    Real.log (Rect.normalizer μ l β) - Real.log (restrictZ μ l β (width β)) ≤ 2 * tail β l)
    (t : ℕ) :
    -2 * tail β (Rect.sizes 1 (Pressure.cube (2*t))) ≤ Physical.drop μ β t - sublevel μ β t ∧
    Physical.drop μ β t - sublevel μ β t ≤ 32 * tail β (Rect.sizes 1 (Pressure.cube t)) := by
  have hs := hn (Rect.sizes 1 (Pressure.cube t))
  have hl := hn (Rect.sizes 1 (Pressure.cube (2*t)))
  unfold Physical.drop sublevel Pressure.test Rect.logZ limited
  constructor
  · linarith only [hs.1,hl.2]
  · linarith only [hs.2,hl.1]

theorem asymptotic {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, (∀ l, 0 < restrictZ μ l b (width b)) ∧
      ∀ t, |Physical.drop μ b t - sublevel μ b t| < ε := by
  filter_upwards [negligible μ,tail_uniform (show 0 < ε / 32 by positivity)] with b hb ht
  refine ⟨fun l => (hb l).1,fun t => ?_⟩
  obtain ⟨h1,h2⟩ := compare μ b (fun l => (hb l).2.2.2) t
  rw [abs_lt]
  constructor
  · linarith only [h1,ht (Rect.sizes 1 (Pressure.cube (2*t))),he]
  · linarith only [h2,ht (Rect.sizes 1 (Pressure.cube t))]

theorem fits_late : ∀ᶠ b : ℝ in atTop, Fits μ b := by
  filter_upwards [asymptotic μ (show (0:ℝ)<1/50000 by norm_num)] with b hb
  exact ⟨hb.1,fun t => (hb.2 t).le⟩

omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem recover (hf : Fits μ β) {t : ℕ} (hl : sublevel μ β t ≤ 1/2000) :
    Physical.drop μ β t ≤ 1/1000 := by
  linarith only [hl,(abs_le.mp (hf.2 t)).2]

theorem repeat_test (hf : Fits μ β) {t : ℕ} (ht : 2 ≤ t)
    (hl : Physical.drop μ β t ≤ 1/1000) :
    sublevel μ β (2*t) ≤ 1/2000 := by
  linarith only [Flow.improve μ ht hl,(abs_le.mp (hf.2 (2*t))).1]

end Orbit
