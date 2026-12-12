import MirrorLinks

/-! Sum one temporal-link estimate per site. Each affected plaquette
occurs at most twice. -/
noncomputable section
namespace Mirror
open MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut Matrix.Norms.Frobenius

variable {g : GaugeGroup} {l : Rect.Size} (μ : Measure g.image) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem move_mp [μ.IsHaarMeasure] (x : Rect.Site l) (v : g.image) :
    MeasurePreserving (move x v) (Rect.prior g l μ) (Rect.prior g l μ) := by
  let f (e : Rect.Site l × YangMills.Axis) (u : g.image) :=
    if e = (x,timeAxis) then v*u else u
  have hf (e : Rect.Site l × YangMills.Axis) : MeasurePreserving (f e) μ μ := by
    by_cases he : e = (x,timeAxis)
    · simp only [f, he, if_true]
      exact measurePreserving_mul_left μ v
    simp only [f, he, if_false]
    exact MeasurePreserving.id μ
  exact measurePreserving_pi (fun _ => μ) (fun _ => μ) hf

def factor : ℝ := 512 * (1 + Real.exp 1)

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem summed {β : ℝ} (hb : 0 < β)
    (hs : ∀ U : Rect.Configuration g l, (∑ x : Rect.Site l, localCost x U) ≤
      2 * Rect.wilsonEnergy U)
    (hl : ∀ x : Rect.Site l, Rect.normalizer μ l β ≤ 256 * (1 + Real.exp 1) *
      ∫ U, Seam.base β U * (β * localCost x U) ∂(Rect.prior g l μ)) :
    (Fintype.card (Rect.Site l) : ℝ) / factor ≤
      (∫ U, Seam.base β U * (β * Rect.wilsonEnergy U) ∂(Rect.prior g l μ)) /
        Rect.normalizer μ l β := by
  let ν := Rect.prior g l μ
  let f (x : Rect.Site l) (U : Rect.Configuration g l) := Seam.base β U * (β * localCost x U)
  let F (U : Rect.Configuration g l) := Seam.base β U * (β * Rect.wilsonEnergy U)
  have hw := Seam.base_cont g l β
  have hf (x : Rect.Site l) : Integrable (f x) ν :=
    (hw.mul (continuous_const.mul (localCost_cont g x))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF : Integrable F ν :=
    (hw.mul (continuous_const.mul (Rect.continuous_energy g l))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (∑ x, ∫ U, f x U ∂ν) ≤ 2 * ∫ U, F U ∂ν := by
    rw [← integral_finsetSum _ (fun x _ => hf x), ← integral_const_mul]
    apply integral_mono (integrable_finsetSum _ (fun x _ => hf x)) (hF.const_mul 2)
    intro U
    simp only [f,F,← Finset.mul_sum]
    have hp : 0 ≤ Seam.base β U := (Real.exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs U) hb.le) hp]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun x _ => hl x
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  rw [div_le_div_iff₀ factor_pos (Rect.positive μ β l)]
  apply hsum.trans
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 256 * (1 + Real.exp 1))).trans ?_
  unfold factor F ν
  exact le_of_eq (by ring)

end Mirror
