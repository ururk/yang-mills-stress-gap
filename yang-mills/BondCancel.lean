import SliceRows
import BondDensity

/-! A signed part of the paired density invariant under a suitable
exchange gives zero against all local differences. Each summand can
use a different exchange. -/
noncomputable section
namespace Bond
open Slice MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut

variable {g : GaugeGroup} {l : Rect.Size} (μ : Measure g.image) [IsProbabilityMeasure μ]

abbrev prior₂ (g : GaugeGroup) (l : Rect.Size) (μ : Measure g.image) :=
  (Rect.prior g l μ).prod (Rect.prior g l μ)

def Cancels (h : ℕ+) (u : Twins g l → ℝ) : Prop :=
  ∀ f : Rect.Configuration g l → Rect.Configuration g l → ℝ,
    Continuous (Function.uncurry f) → Local h f →
    (∫ z, u z * (direct h f z - crossed h f z) ∂prior₂ g l μ) = 0

theorem exchange {h : ℕ+} (hl : (l timeAxis).val = 2*2*h.val)
    {u : Twins g l → ℝ} (hu : Continuous u)
    (P : Rect.Edge l → Prop) (ha : ∀ e, level (3*h.val) e → P e)
    (hb : ∀ e, level h.val e → ¬ P e) (hi : ∀ z, u (flipAt P z) = u z) :
    Cancels μ h u := by
  intro f hc hf
  let ν := prior₂ g l μ
  have hm : MeasurePreserving (flipAt P) ν ν := flip_mp μ P
  have hj : Continuous (fun z => u z * direct h f z) := hu.mul (direct_cont h hc)
  have hk : Continuous (fun z => u z * crossed h f z) := hu.mul (crossed_cont h hc)
  simp_rw [mul_sub]
  rw [integral_sub (compact_int hj) (compact_int hk)]
  apply sub_eq_zero.mpr
  have he := integral_map (μ:=ν) hm.measurable.aemeasurable hj.aestronglyMeasurable
  rw [hm.map_eq] at he
  simp only [hi, sections h hl hf P ha hb] at he
  exact he

theorem cancel_sum {h : ℕ+} {I : Type} (s : Finset I) (u : I → Twins g l → ℝ)
    (hc : ∀ j ∈ s, Continuous (u j)) (he : ∀ j ∈ s, Cancels μ h (u j)) :
    Cancels μ h (fun z => ∑ j ∈ s, u j z) := by
  intro f hf hl
  simp_rw [Finset.sum_mul]
  have hi (j) (hj : j ∈ s) : Integrable (fun z => u j z * (direct h f z - crossed h f z))
      (prior₂ g l μ) := compact_int ((hc j hj).mul ((direct_cont h hf).sub (crossed_cont h hf)))
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun j hj => he j hj f hf hl

theorem residual {h : ℕ+} {β : ℝ} {u : Twins g l → ℝ}
    (hc : Continuous u) (he : Cancels μ h u)
    {f : Rect.Configuration g l → Rect.Configuration g l → ℝ}
    (hf : Continuous (Function.uncurry f)) (hl : Local h f) (hu : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) :
    (∫ z, density β z * (direct h f z - crossed h f z) ∂prior₂ g l μ) ≤
      ∫ z, |density β z - u z| ∂prior₂ g l μ := by
  have hd := density_cont g l β
  have hi := (direct_cont h hf).sub (crossed_cont h hf)
  have hd1 : Integrable (fun z => density β z * (direct h f z - crossed h f z))
      (prior₂ g l μ) := compact_int (hd.mul hi)
  have hc1 : Integrable (fun z => u z * (direct h f z - crossed h f z))
      (prior₂ g l μ) := compact_int (hc.mul hi)
  rw [← sub_zero (∫ z, density β z * _ ∂prior₂ g l μ), ← he f hf hl,
    ← integral_sub hd1 hc1]
  refine integral_mono (hd1.sub' hc1)
    (compact_int (hd.sub hc).abs) ?_
  intro z
  change density β z * _ - u z * _ ≤ |density β z - u z|
  rw [← sub_mul]
  have hb : |direct h f z - crossed h f z| ≤ 1 := by
    apply abs_sub_le_iff.mpr
    exact ⟨(sub_le_self _ (hu _ _).1).trans (hu _ _).2, (sub_le_self _ (hu _ _).1).trans (hu _ _).2⟩
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb)

end Bond
