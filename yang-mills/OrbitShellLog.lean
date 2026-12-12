import OrbitShell
import OrbitFlat
import OrbitPressure

/-! Suppression in volume controls the absolute logarithm error after
the two extensive parts of a pressure difference cancel. -/
noncomputable section
namespace Orbit
open MeasureTheory Filter
open YangMills (GaugeGroup)
open scoped WilsonCut

private theorem scalar_error {Z S r : ℝ} (hz : 0 < Z) (hr : 0 ≤ r) (hr' : r ≤ 1/4)
    (h : 0 ≤ Z - S ∧ Z - S ≤ 2 * r * Z) :
    0 < S ∧ 0 ≤ Real.log Z - Real.log S ∧ Real.log Z - Real.log S ≤ 4*r := by
  have he : Z ≤ 2*S := by linarith only [h.2,mul_le_mul_of_nonneg_right hr' hz.le]
  have hp : 0 < S := by linarith only [hz,he]
  refine ⟨hp,sub_nonneg.mpr (Real.log_le_log hp (sub_nonneg.mp h.1)),?_⟩
  rw [← Real.log_div hz.ne' hp.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hz hp)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  linarith only [h.2,mul_le_mul_of_nonneg_left he hr]

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem shell_log (hg : g.IsSimple) {M : ℝ} (hm : 0 ≤ M) (hs : Real.exp (-M) ≤ 1/4) :
    ∀ᶠ β : ℝ in atTop, ∀ l : Rect.Size, (∀ a, 2 ≤ (l a).val) →
      0 < shell μ l β ∧ 0 ≤ Real.log (Rect.normalizer μ l β) - Real.log (shell μ l β) ∧
      Real.log (Rect.normalizer μ l β) - Real.log (shell μ l β) ≤ 4 * suppression M l := by
  filter_upwards [shell_mass μ hg M] with β h l hl
  exact scalar_error (Rect.positive μ β l) (Real.exp_pos _).le
    ((suppression_le hm l).trans hs) (h l hl)

def core (β : ℝ) (t : ℕ) :=
  Pressure.test (fun x => Real.log (shell μ (Rect.sizes 1 x) β)) t

theorem core_error (hg : g.IsSimple) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ t, |Physical.drop μ β t - core μ β t| < ε := by
  have hε : (0:ℝ) < min (1/4) (ε/64) := by positivity
  obtain ⟨M,hm,hm'⟩ := ((eventually_ge_atTop 0).and
    ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually (gt_mem_nhds hε))).exists
  have hb : Real.exp (-M) < min (1/4) (ε/64) := hm'
  filter_upwards [shell_log μ hg hm (lt_min_iff.mp hb).1.le] with β h t
  have hl (x : Pressure.Box) : 0 ≤ Rect.logZ μ β 1 x -
      Real.log (shell μ (Rect.sizes 1 x) β) ∧
      Rect.logZ μ β 1 x - Real.log (shell μ (Rect.sizes 1 x) β) < ε/16 := by
    have hv := h (Rect.sizes 1 x) (by intro a; simp [Rect.sizes])
    refine ⟨hv.2.1,hv.2.2.trans_lt ?_⟩
    linarith only [suppression_le hm (Rect.sizes 1 x),(lt_min_iff.mp hb).2]
  have h1 := hl (Pressure.cube t)
  have h2 := hl (Pressure.cube (2*t))
  unfold Physical.drop core Pressure.test
  rw [abs_lt]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,he]

end Orbit
