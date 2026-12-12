import OrbitAction
import MirrorUnitary

/-! A fixed open neighborhood controls the action per site in every box.
The product Haar probability of this event gives a lower bound on the
log partition function that is uniform in the lattice sizes. -/
noncomputable section
namespace Orbit
open YangMills (Axis Directions GaugeGroup)
open MeasureTheory
open scoped WilsonCut Matrix.Norms.Frobenius

variable {g : GaugeGroup}

private theorem square {δ : ℝ} {a b c d : g.image}
    (ha : Mirror.w a < δ/96) (hb : Mirror.w b < δ/96)
    (hc : Mirror.w c < δ/96) (hd : Mirror.w d < δ/96) :
    Mirror.w (a * (b * (c⁻¹ * d⁻¹))) ≤ δ/6 := by
  rw [← mul_assoc a b]
  have h := Mirror.w_mul c⁻¹ d⁻¹
  rw [Mirror.w_inv, Mirror.w_inv] at h
  linarith only [ha, hb, hc, hd, h, Mirror.w_mul a b, Mirror.w_mul (a*b) (c⁻¹*d⁻¹)]

theorem explicit_neighborhood (g : GaugeGroup) {δ : ℝ} (hδ : 0 < δ) :
    let S := {v : g.image | Mirror.w v < δ/96}
    IsOpen S ∧ (1:g.image) ∈ S ∧
      ∀ (l : Rect.Size) (U : Rect.Configuration g l), (∀ e, U e ∈ S) →
        Rect.wilsonEnergy U ≤ δ * Fintype.card (Rect.Site l) := by
  have hc : Continuous (Mirror.w (g:=g)) := by
    have ht : Continuous (fun u : g.image => u.val.val) :=
      continuous_id.subtype_val.subtype_val
    exact continuous_const.sub ((Complex.continuous_re.comp ht.matrix_trace).div_const _)
  refine ⟨isOpen_lt hc continuous_const, ?_, ?_⟩
  · have hn : ((g.n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    change 1 - (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re /
      ((g.n+1 : ℕ) : ℝ) < δ/96
    rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re, div_self hn, sub_self]
    positivity
  intro l U hU
  calc
    _ ≤ ∑ _ : Rect.Site l × Directions, δ/6 := by
      unfold Rect.wilsonEnergy
      refine Finset.sum_le_sum fun p _ => ?_
      let i := p.2.val.1
      let j := p.2.val.2
      exact square (hU (p.1,i)) (hU (p.1 + Pi.single i 1,j))
        (hU (p.1 + Pi.single j 1,i)) (hU (p.1,j))
    _ = _ := by
      have hD : Fintype.card Directions = 6 := by decide
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hD, nsmul_eq_mul]
      push_cast
      ring

theorem neighborhood (g : GaugeGroup) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Set g.image, IsOpen S ∧ (1:g.image) ∈ S ∧
      ∀ (l : Rect.Size) (U : Rect.Configuration g l), (∀ e, U e ∈ S) →
        Rect.wilsonEnergy U ≤ δ * Fintype.card (Rect.Site l) := by
  exact ⟨_, explicit_neighborhood g hδ⟩

theorem explicit_patch (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {δ : ℝ} (hδ : 0 < δ) (l : Rect.Size) (β : ℝ) (hβ : 0 ≤ β) :
    -(β*δ - 4 * Real.log (μ.real {v : g.image | Mirror.w v < δ/96})) *
      Fintype.card (Rect.Site l) ≤ Real.log (Rect.normalizer μ l β) := by
  let S := {v : g.image | Mirror.w v < δ/96}
  obtain ⟨ho,ho1,hS⟩ := explicit_neighborhood g hδ
  have hp : 0 < μ.real S :=
    ENNReal.toReal_pos (ho.measure_pos μ ⟨1,ho1⟩).ne' (measure_ne_top μ S)
  change -(β*δ - 4 * Real.log (μ.real S)) * Fintype.card (Rect.Site l) ≤ _
  let ν := Rect.prior g l μ
  let A : Set (Rect.Configuration g l) := Set.pi Set.univ (fun _ => S)
  have hm : MeasurableSet A := MeasurableSet.pi Set.countable_univ fun _ _ => ho.measurableSet
  have hv : ν.real A = (μ.real S)^(Fintype.card (Rect.Site l)*4) := by
    simp only [ν, A, Rect.prior, measureReal_def, Measure.pi_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_prod, show Fintype.card Axis = 4 from Fintype.card_fin 4,
      ENNReal.toReal_pow]
  have hi : Integrable (fun U => Real.exp (-β * Rect.wilsonEnergy U)) ν :=
    (continuous_const.mul (Rect.continuous_energy g l)).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hl : ν.real A * Real.exp (-β * (δ * Fintype.card (Rect.Site l))) ≤
      Rect.normalizer μ l β := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine le_trans (setIntegral_mono_on integrableOn_const hi.integrableOn hm ?_)
      (setIntegral_le_integral hi (ae_of_all ν fun _ => (Real.exp_pos _).le))
    intro U hU
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (hS l U (Set.mem_univ_pi.mp hU)) (neg_nonpos.mpr hβ))
  rw [hv] at hl
  refine le_trans ?_ (Real.log_le_log (by positivity) hl)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  push_cast
  exact le_of_eq (by ring)

theorem patch (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (l : Rect.Size) (β : ℝ), 0 ≤ β →
      -(β*δ+c) * Fintype.card (Rect.Site l) ≤ Real.log (Rect.normalizer μ l β) := by
  let S := {v : g.image | Mirror.w v < δ/96}
  have hu : μ.real S ≤ 1 := by simp
  refine ⟨-(4 * Real.log (μ.real S)), neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos (by positivity) hu)), ?_⟩
  intro l β hβ
  exact explicit_patch μ hδ l β hβ

end Orbit
