import MirrorAverage
import MirrorGeometry
import MirrorPositive
import MirrorShift

/-! The matched input uses just one plaquette and its reflected copy,
with the same change of coupling on the two strips. -/
noncomputable section
namespace Mirror
open YangMills (GaugeGroup timeAxis)
open MeasureTheory Seam
open scoped WilsonCut

variable {g : GaugeGroup} {l : Rect.Size} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) {h : ℕ} [NeZero h]

def matched (h : ℕ) [NeZero h] (s : ℝ) (p : Face l) :=
  cov (Rect.prior g l μ) (base β) (bill β (firstCut h)) (bill β (secondCut h))
    s s (observable p) (observable p ∘ reflect h)

/-- An upper bound for the squared speed. -/
def budget (l : Rect.Size) (h : ℕ) [NeZero h] (s : ℝ) :=
  β^2 * mass l h * ∑ p : Face l, share 1 (firstCut h) p * matched μ β h s p

def cost (l : Rect.Size) (h : ℕ) [NeZero h] :=
  (∫ s in (0:ℝ)..1, Real.sqrt (budget μ β l h s))^2

variable [μ.IsHaarMeasure]

omit [NeZero h] in
theorem reflected (hl : (l timeAxis).val = 2*(2*h)*1) :
    RP (Rect.prior g l μ) (base β) (reflect h) (side h) :=
  shift_rp μ β h (rect_rp μ β ⟨2*h,by omega⟩)

theorem matched_pos (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1)
    (s : ℝ) (p : Face l) (hu : 0 < share 1 (firstCut h) p) :
    0 ≤ matched μ β h s p := by
  have hp := reflected μ β hl
  have ha := bill_cont g l β (firstCut h)
  have hf := observable_cont g p
  unfold matched
  rw [bill_reflect β hh hl, ← centered_cov hp (base_cont g l β) (fun _ => Real.exp_pos _) ha hf hf]
  exact hp.pos (center_cont _ _ _ ha hf s)
    (center_local _ _ _ (local_bill β hh hl) (local_observable hh hl p hu) s)

theorem budget_cont (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1) :
    Continuous (budget μ β l h) := by
  have hp := reflected μ β hl
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_const.mul ?_)
  unfold matched
  rw [bill_reflect β hh hl]
  exact cov_cont hp (base_cont g l β) (fun _ => Real.exp_pos _) (bill_cont g l β _)
    (observable_cont g p) ((observable_cont g p).comp hp.cont)

theorem speed (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1) (s : ℝ) :
    connected μ β l h s s ≤ budget μ β l h s := by
  have hp := reflected μ β hl
  have hb := weighted hp (base_cont g l β) (fun _ => Real.exp_pos _)
    (bill_cont g l β (firstCut h)) (local_bill β hh hl) s observable (observable_cont g)
    (share 1 (firstCut h)) (share_nonneg _ _) (local_observable hh hl) β
    (fun U => congrArg (β * ·) (Rect.translated 1 (firstCut h) U))
  rw [total 1 (by decide) hl (by omega : 2 ≤ 2*h)] at hb
  unfold connected budget matched
  rw [bill_reflect β hh hl]
  exact hb

theorem budget_nonneg (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1) (s : ℝ) :
    0 ≤ budget μ β l h s := by
  apply le_trans _ (speed μ β hh hl s)
  have ha := bill_cont g l β (firstCut h)
  have hp := reflected μ β hl
  have hk := local_bill (g:=g) β hh hl
  unfold connected
  rw [bill_reflect β hh hl, ← centered_norm hp (base_cont g l β) (fun _ => Real.exp_pos _) ha]
  exact hp.pos (center_cont _ _ _ ha ha s) (center_local _ _ _ hk hk s)

end Mirror
