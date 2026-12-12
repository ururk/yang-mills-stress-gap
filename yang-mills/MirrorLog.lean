import MirrorWilson
import MirrorFace

/-! Optimize the scalar rescaling in a two-transfer trace inequality. -/
noncomputable section
namespace Mirror
open MeasureTheory Seam Real
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut

theorem log_bound {X Y Z : ℝ} (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    {h : ℕ} (hh : 0 < h)
    (ht : ∀ r : ℝ, (h:ℝ)*r^2*Z ≤ r^(2*h)*Y + ((h:ℝ)-1)*X) :
    log Z - log X ≤ (log Y - log X) / h := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  let r := exp ((log X - log Y) / (2*h))
  have hr : 0 < r := exp_pos _
  have he : r^(2*h)*Y = X := by
    apply log_injOn_pos (mul_pos (pow_pos hr _) hy) hx
    rw [log_mul (pow_pos hr _).ne' hy.ne',log_pow]
    unfold r
    rw [log_exp]
    push_cast
    field_simp
    ring
  have ht' := ht r
  rw [he] at ht'
  have hi : r^2 * Z ≤ X := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [ht']
  have hl := Real.log_le_log (mul_pos (pow_pos hr 2) hz) hi
  rw [log_mul (pow_pos hr _).ne' hz.ne',log_pow] at hl
  unfold r at hl
  rw [log_exp] at hl
  push_cast at hl
  field_simp at hl ⊢
  linarith only [hl]

variable {g : GaugeGroup} {l : Rect.Size} {β : ℝ} {h : ℕ} [NeZero h]

theorem nonneg_bill (hb : 0 ≤ β) (U : Rect.Configuration g l) :
    0 ≤ bill β (firstCut h) U := by
  unfold bill layer
  rw [Rect.translated]
  apply mul_nonneg hb
  apply Finset.sum_nonneg
  intro p _
  apply mul_nonneg (share_nonneg 1 (firstCut h) p)
  have he := (abs_le.mp (face_range p U)).1
  change 0 ≤ observable p U
  linarith only [he]

end Mirror
