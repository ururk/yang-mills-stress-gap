import MirrorEntropy
import MirrorExtensive
import MirrorUnitary

/-! A single-link displacement at the natural Wilson scale gives a
volume-order lower bound for a change in the bare coupling. -/
noncomputable section
namespace Mirror
open MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut

variable {g : GaugeGroup} {l : Rect.Size} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] {β : ℝ} {v : g.image}

theorem energy_floor (hβ : 0 < β) (hv : β * w v = 1/64)
    (hu : ∀ (x : Rect.Site l) U, localCost x (move x v U) ≤ 2 * localCost x U + 24 * w v)
    (hd : ∀ (x : Rect.Site l) U, w v ≤ 2 * localCost x U + 2 * localCost x (move x v U)) :
    (Fintype.card (Rect.Site l) : ℝ) / factor ≤
      (∫ U, Seam.base β U * (β * Rect.wilsonEnergy U) ∂(Rect.prior g l μ)) /
        Rect.normalizer μ l β := by
  apply summed μ hβ localCost_sum
  intro x
  apply perturbed (move_mp μ x v) hβ (Rect.continuous_energy g l) (localCost_cont g x)
    (localCost_nonneg x) (move_energy x v)
  intro U hU
  constructor
  · linarith only [hU,hv,mul_le_mul_of_nonneg_left (hd x U) hβ.le]
  linarith only [hU,hv,mul_le_mul_of_nonneg_left (hu x U) hβ.le]

theorem log_floor (hβ : 0 < β) (hv : β * w v = 1/64)
    (hu : ∀ (x : Rect.Site l) U, localCost x (move x v U) ≤ 2 * localCost x U + 24 * w v)
    (hd : ∀ (x : Rect.Site l) U, w v ≤ 2 * localCost x U + 2 * localCost x (move x v U))
    {c : ℝ} (hc : 0 ≤ c) :
    c * ((Fintype.card (Rect.Site l) : ℝ) / factor) ≤
      Real.log (Rect.normalizer μ l (β-c*β)) - Real.log (Rect.normalizer μ l β) := by
  apply (mul_le_mul_of_nonneg_left (energy_floor μ hβ hv hu hd) hc).trans
  rw [← mul_div_assoc]
  exact entropy (Rect.prior g l μ) (Rect.continuous_energy g l) β hc

/-- Right side of Mirror.integrated. -/
def majorant (β : ℝ) (l : Rect.Size) (h : ℕ) (b c : ℝ) : ℝ :=
  (Real.log (Rect.normalizer μ l (β-c*β)) - Real.log (Rect.normalizer μ l β)) /
    (h * (4*(c-b)))

omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem majorant_floor {b c : ℝ} (hb : 0 ≤ b) (hc : b < c) {h : ℕ} (hh : 0 < h)
    (he : c * ((Fintype.card (Rect.Site l) : ℝ) / factor) ≤
      Real.log (Rect.normalizer μ l (β-c*β)) - Real.log (Rect.normalizer μ l β)) :
    (Fintype.card (Rect.Site l) : ℝ) / (4 * h * factor) ≤ majorant μ β l h b c := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have hf := factor_pos
  unfold majorant
  apply (le_div_iff₀ (mul_pos hp (mul_pos (by norm_num : (0:ℝ) < 4) (sub_pos.mpr hc)))).mpr
  apply le_trans _ he
  field_simp
  exact sub_le_self _ hb

theorem above_threshold {h : ℕ} (hh : 0 < h) (hl : (l timeAxis).val = 2*(2*h)*1) :
    (1:ℝ)/30001 < (Fintype.card (Rect.Site l) : ℝ) / (4 * h * factor) := by
  let f (x : ZMod (l timeAxis).val) : Rect.Site l := Pi.single timeAxis x
  have hi : Function.Injective f := by
    intro x y he
    simpa only [f,Pi.single_eq_same] using congrFun he timeAxis
  have hv := Fintype.card_le_of_injective f hi
  rw [ZMod.card,hl] at hv
  have hV : 4 * (h : ℝ) ≤ Fintype.card (Rect.Site l) := by
    exact_mod_cast (show 4*h ≤ Fintype.card (Rect.Site l) by omega)
  have hf := factor_pos
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  apply (lt_div_iff₀ (by positivity)).mpr
  apply lt_of_lt_of_le _ hV
  unfold factor
  linarith only [hp, mul_lt_mul_of_pos_left Real.exp_one_lt_three hp]

end Mirror
