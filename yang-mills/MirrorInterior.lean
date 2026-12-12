import MirrorLoop
import MirrorSlope
import MirrorLog

/-! A bound from the unmarked partition functions at two couplings.
The integral here concerns the whole-strip covariance, before estimating
it by the individual plaquettes. -/
noncomputable section
namespace Mirror
open MeasureTheory Seam
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {β : ℝ} {l : Rect.Size} {h : ℕ} [NeZero h]

omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem unmarked (β : ℝ) (l : Rect.Size) (h : ℕ) [NeZero h] :
    tilt (Rect.prior g l μ) (base β) (bill β (firstCut h)) (bill β (secondCut h)) 0 0 =
      Rect.normalizer μ l β := by
  simp [tilt,base,Rect.normalizer]

theorem two_strips (β : ℝ) (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1) (s : ℝ) :
    Real.log (tilt (Rect.prior g l μ) (base β) (bill β (firstCut h))
      (bill β (secondCut h)) s s) - Real.log (Rect.normalizer μ l β) ≤
      (Real.log (Rect.normalizer μ l (β-s*β)) - Real.log (Rect.normalizer μ l β)) / h := by
  exact log_bound (Rect.positive μ β l) (Rect.positive μ (β-s*β) l)
    (tilt_pos _ (base_cont g l β) (fun _ => Real.exp_pos _)
      (bill_cont g l β _) (bill_cont g l β _) s s) (by omega : 0 < h)
    (tilt_bound μ β hh hl s)

theorem integrated (hβ : 0 ≤ β) (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1)
    {b c : ℝ} (hb : 0 ≤ b) (hc : b < c) :
    (∫ s in (0:ℝ)..b, connected μ β l h s s) ≤
      (Real.log (Rect.normalizer μ l (β-c*β)) - Real.log (Rect.normalizer μ l β)) /
        (h * (4*(c-b))) := by
  have he := integral_mixed (reflected μ β hl) (base_cont g l β) (fun _ => Real.exp_pos _)
    (bill_cont g l β _) (local_bill β hh hl) (nonneg_bill hβ) hb hc
  rw [← bill_reflect β hh hl, unmarked] at he
  apply he.trans
  rw [← div_div _ (h:ℝ)]
  exact div_le_div_of_nonneg_right (two_strips μ β hh hl c)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sub_nonneg.mpr hc.le))

end Mirror
