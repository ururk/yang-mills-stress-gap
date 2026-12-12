import BondCancel
import BondPaths
import BondGeometry
import BondScale

/-! Discard exactly the terms whose active components connect the
sections. What remains cancels against every local difference. -/
noncomputable section
namespace Bond
open Slice MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

def good (h : ℕ+) (s : Finset (Face l)) :=
  Separates support (level (3*h.val)) (level h.val) s

def separated (β : ℝ) (h : ℕ+) (z : Twins g l) :=
  ∑ s ∈ Finset.univ.filter (good (l:=l) h), term β s z

theorem separated_cont (β : ℝ) (h : ℕ+) :
    Continuous (separated (g:=g) (l:=l) β h) :=
  continuous_finsetSum _ fun s _ => term_cont β s

theorem separated_cancel (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)
    (h : ℕ+) (hl : (l timeAxis).val = 2*2*h.val) :
    Cancels μ h (separated (l:=l) β h) := by
  apply cancel_sum μ (Finset.univ.filter (good h)) (term β) (fun s _ => term_cont _ _)
  intro s hs
  obtain ⟨P,ha,hb,hp⟩ := (Finset.mem_filter.mp hs).2
  exact exchange μ hl (term_cont β s) P ha hb (term_flip β hp)

theorem separated_le {β : ℝ} (hb : 0 ≤ β) (h : ℕ+) (z : Twins g l) :
    separated β h z ≤ density β z := by
  rw [← term_sum β z]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun s _ _ => term_nonneg hb s z)

private theorem count {m : ℕ} {β : ℝ} {h : ℕ+} (hb : 0 ≤ β)
    (hm : m ≤ 6*(8*h.val)^4 * 24^(2*h.val)) :
    (m:ℝ) * (1 - base β)^(2*h.val) ≤ estimate β h := by
  have hq : 0 ≤ 1 - base β :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hb]))
  unfold estimate rate
  rw [mul_pow 24, ← mul_assoc]
  have ht : (m:ℝ) ≤ 6 * (8 * (h.val:ℝ))^4 * 24^(2*h.val) := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right ht (pow_nonneg hq _)

private theorem majorize {a b u v : ℝ} (ha : 0 ≤ a) (hl : b ≤ a)
    (h : (1 - u) * a ≤ b) (he : u ≤ v) : |a - b| ≤ v*a := by
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [h,mul_le_mul_of_nonneg_right he ha]

private theorem witnesses (h : ℕ+) (i : Fin 4) :
    ∃ R : Finset (Finset (Face (shape h i))), R.card ≤ 6 * (8*h.val)^4 * 24^(2*h.val) ∧
      (∀ r ∈ R, r.card = 2*h.val) ∧ ∀ s, ¬ good h s → ∃ r ∈ R, r ⊆ s := by
  obtain ⟨H,ha,hb,hl⟩ := height h i
  have hn : 1 ≤ 2*h.val := (show 1 ≤ 2 by decide).trans (Nat.le_mul_of_pos_right 2 h.property)
  obtain ⟨R,hR,hr,hs⟩ := paths (support (l:=shape h i)) (level (3*h.val)) (level h.val)
    H 24 (2*h.val) hn ha hb hl degree_sharp
  exact ⟨R,hR.trans (Nat.mul_le_mul_right _ (face_card h i)),hr,hs⟩

private theorem with_witnesses {β : ℝ} (hb : 0 ≤ β) (h : ℕ+) (z : Twins g l)
    (R : Finset (Finset (Face l))) (hr : R.card ≤ 6 * (8*h.val)^4 * 24^(2*h.val))
    (hn : ∀ r ∈ R, r.card = 2*h.val) (hs : ∀ s, ¬ good h s → ∃ r ∈ R, r ⊆ s) :
    |density β z - separated β h z| ≤ estimate β h * density β z := by
  have hc : 0 ≤ base β := (Real.exp_pos _).le
  have he := count (h:=h) hb hr
  have h0 : 0 ≤ density β z := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have ht := good_bound hc (factor_range hb z) (good h) R hs hn
  rw [factors] at ht
  exact majorize h0 (separated_le hb h z) ht he

theorem mass_estimate {β : ℝ} (hb : 0 ≤ β) (h : ℕ+) (i : Fin 4)
    (z : Twins g (shape h i)) :
    |density β z - separated β h z| ≤ estimate β h * density β z := by
  obtain ⟨R,hr,hn,hs⟩ := witnesses h i
  exact with_witnesses hb h z R hr hn hs

end Bond
