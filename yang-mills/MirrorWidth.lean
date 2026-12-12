import MirrorRange
import MirrorFace
import MirrorTail

/-! Thin parameter sets cannot by themselves obstruct the pressure test.
The width estimate is uniform over the representation and the coupling. -/
noncomputable section
namespace Mirror
open MeasureTheory Seam
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut

variable {g : GaugeGroup} {l : Rect.Size} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) {h : ℕ} [NeZero h]

/-- Lebesgue measure of the interior parameters where the weighted
diagonal estimate exceeds the square of the chosen threshold. -/
def width (l : Rect.Size) (h : ℕ) [NeZero h] (d : ℝ) :=
  volume.real ({s | d^2 < budget μ β l h s} ∩ Set.Ioo 0 1)

omit [IsProbabilityMeasure μ] in
theorem high_pair (hl : (l timeAxis).val = 2*(2*h)*1) {s D : ℝ}
    (hx : D < budget μ β l h s) :
    ∃ p : Face l, 0 < share 1 (firstCut h) p ∧
      D < (β * mass l h)^2 * matched μ β h s p := by
  by_contra! hn
  exact hx.not_ge (budget_le μ β hl s hn)

variable [μ.IsHaarMeasure]

theorem budget_upper (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1) (s : ℝ) :
    Real.sqrt (budget μ β l h s) ≤ |β * mass l h| := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  apply budget_le μ β hl
  intro p _
  apply mul_le_of_le_one_right (sq_nonneg _)
  unfold matched
  rw [bill_reflect β hh hl]
  exact cov_le_one (reflected μ β hl) (base_cont g l β) (fun _ => Real.exp_pos _)
    (bill_cont g l β _) (observable_cont g p) (face_range p) s

theorem width_bound (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1) {d : ℝ} (hd : 0 ≤ d) :
    cost μ β l h ≤ (d + width μ β l h d * |β * mass l h|)^2 :=
  pow_le_pow_left₀ (intervalIntegral.integral_nonneg_of_forall zero_le_one
    (fun _ => Real.sqrt_nonneg _))
    (tail_bound (budget_cont μ β hh hl) hd (budget_upper μ β hh hl)) 2

theorem width_test (hh : 2 ≤ h)
    (hs : ∀ i, width μ β (box h i) h (1/350) * |β * mass (box h i) h| ≤ 1/350) :
    Small μ β h := by
  intro i
  apply (width_bound μ β hh (Seam.length i) (show (0:ℝ) ≤ 1/350 by norm_num)).trans
  have hpos : 0 ≤ width μ β (box h i) h (1/350) := measureReal_nonneg
  apply (pow_le_pow_left₀ (by positivity) (add_le_add_right (hs i) (1/350)) 2).trans
  norm_num

theorem wide (hh : 2 ≤ h) (hx : 1/1000 < Physical.drop μ β (2*h)) :
    ∃ i, 1/350 < width μ β (box h i) h (1/350) * |β * mass (box h i) h| := by
  by_contra! hn
  exact hx.not_ge (test μ β hh (width_test μ β hh hn))

theorem witness (hh : 2 ≤ h) (hx : 1/1000 < Physical.drop μ β (2*h)) :
    ∃ i, ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ p : Face (box h i), 0 < share 1 (firstCut h) p ∧
      1/30001 < (β * mass (box h i) h)^2 * matched μ β h s p := by
  by_contra! hn
  apply hx.not_ge
  apply test μ β hh
  intro i
  have hl := Seam.length (h:=h) i
  apply (cost_le μ β hh hl).trans
  have hb := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) zero_le_one
    ((budget_cont μ β hh hl).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (fun s hs => budget_le μ β hl s (D:=1/30001) (hn i s hs))
  simpa using hb

end Mirror
