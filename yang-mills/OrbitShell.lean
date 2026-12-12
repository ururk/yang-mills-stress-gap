import OrbitBand
import OrbitCold
import OrbitCooling
import OrbitHardGauge

/-! Exponential control of both discarded tails in the number of sites.
The decay exponent can be prescribed before choosing the coupling. -/
noncomputable section
namespace Orbit
open MeasureTheory Filter
open YangMills (GaugeGroup)
open scoped Topology WilsonCut

def shell {g : GaugeGroup} (μ : Measure g.image) (l : Rect.Size) (β : ℝ) :=
  restrictZ μ l β (top β) - restrictZ μ l β (bottom β)

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]

theorem shell_integral (l : Rect.Size) {β : ℝ} (hb : bottom β ≤ top β) :
    shell μ l β =
      ∫ U : Rect.Configuration g l in {U | bottom β * Fintype.card (Rect.Site l) <
        Rect.wilsonEnergy U ∧ Rect.wilsonEnergy U ≤ top β * Fintype.card (Rect.Site l)},
        Real.exp (-β * Rect.wilsonEnergy U) ∂(Rect.prior g l μ) :=
  shell_eq μ l β hb

theorem shell_le (l : Rect.Size) (β : ℝ) :
    shell μ l β ≤ Rect.normalizer μ l β := by
  have h0 : 0 ≤ restrictZ μ l β (bottom β) := integral_nonneg (fun _ => (Real.exp_pos _).le)
  apply (sub_le_self _ h0).trans
  have hi : Integrable (fun U => Real.exp (-β * Rect.wilsonEnergy U)) (Rect.prior g l μ) :=
    (continuous_const.mul (Rect.continuous_energy g l)).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact setIntegral_le_integral hi (ae_of_all _ fun _ => (Real.exp_pos _).le)

variable [μ.IsHaarMeasure]

theorem shell_fix (β : ℝ) {l : Rect.Size} {T : Finset (Rect.Edge l)} (ht : Fixable T) :
    shell μ l β =
    (∫ U : Rect.Configuration g l in
      {U | Rect.wilsonEnergy (clip T U) ≤ top β * Fintype.card (Rect.Site l)},
      Real.exp (-β * Rect.wilsonEnergy (clip T U)) ∂(Rect.prior g l μ)) -
    (∫ U : Rect.Configuration g l in
      {U | Rect.wilsonEnergy (clip T U) ≤ bottom β * Fintype.card (Rect.Site l)},
      Real.exp (-β * Rect.wilsonEnergy (clip T U)) ∂(Rect.prior g l μ)) :=
  congrArg₂ (· - ·) (restrict_fix μ β (top β) ht) (restrict_fix μ β (bottom β) ht)

theorem below_band (hg : g.IsSimple) (M : ℝ) :
    ∀ᶠ β : ℝ in atTop, ∀ l : Rect.Size, (∀ a, 2 ≤ (l a).val) →
      restrictZ μ l β (bottom β) ≤ suppression M l * Rect.normalizer μ l β := by
  obtain ⟨K,hK,hp⟩ := cold_comparison μ hg (M+1)
  have hz := bottom_scaled.const_mul (K-1)
  rw [mul_zero] at hz
  filter_upwards [eventually_ge_atTop (0:ℝ),hp,hz.eventually (gt_mem_nhds zero_lt_one)]
    with β hb he h1 l hl
  apply (cold (δ:=bottom β) μ l hb hK (he l hl)).trans
  apply mul_le_mul_of_nonneg_right _ (Rect.positive μ β _).le
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_assoc]
  linarith only [h1]

theorem shell_mass (hg : g.IsSimple) (M : ℝ) :
    ∀ᶠ β : ℝ in atTop, ∀ l : Rect.Size, (∀ a, 2 ≤ (l a).val) →
      0 ≤ Rect.normalizer μ l β - shell μ l β ∧
      Rect.normalizer μ l β - shell μ l β ≤ 2 * suppression M l * Rect.normalizer μ l β := by
  filter_upwards [above_band μ M,below_band μ hg M] with β hu hd l hl
  refine ⟨sub_nonneg.mpr (shell_le μ l β),?_⟩
  unfold shell
  linarith only [hu l,hd l hl]

end Orbit
