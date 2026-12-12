import ClusterBase
import SlicePressure

/-! On an even axis, put two transfer steps across the original torus.
Four steps of the same kernel give the doubled torus. -/
noncomputable section
namespace Cluster
open Thermal Pressure MeasureTheory Slice
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut ComplexOrder

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) (d b : ℕ+) (x : Box) (i : Fin 4)

def amplitude :=
  Slice.wave (Rect.prior g (Rect.oriented d x i) μ)
    (Rect.axisKernel μ β (b*d) (Rect.oriented d x i))

private theorem kernel_symm : Symmetric (Rect.axisKernel μ β (b*d) (Rect.oriented d x i)) :=
  strip_symm (Rect.prior g (Rect.oriented d x i) μ)
    (Rect.boltz g (Rect.oriented d x i) (b*d).val β) 1 (fun _ _ _ => by simp)

variable [μ.IsHaarMeasure]

private theorem original (hx : cube 2 ≤ x) (hi : x i = 2*b.val) :
    partition (Rect.prior g (Rect.oriented d x i) μ)
      (Rect.axisKernel μ β (b*d) (Rect.oriented d x i)) 2 =
      Rect.normalizer μ (Rect.oriented d x i) β := by
  have he : (Rect.oriented d x i timeAxis).val = 2*2*(b*d).val := by
    rw [Rect.length_eq d hx i,hi]
    change 2 * (2*b.val) * d.val = 2*2*(b.val*d.val)
    ring
  exact Rect.partition_eq μ (b*d).val (b*d).property he le_rfl β

private theorem doubled (hx : cube 2 ≤ x) (hi : x i = 2*b.val) :
    partition (Rect.prior g (Rect.oriented d x i) μ)
      (Rect.axisKernel μ β (b*d) (Rect.oriented d x i)) 4 =
      Rect.normalizer μ (Rect.oriented d (doubleAt x i) i) β := by
  have he : (Rect.oriented d (doubleAt x i) i timeAxis).val = 2*4*(b*d).val := by
    rw [Rect.length_eq d (hx.trans (grow x i)) i,
      show doubleAt x i i = 2*x i by simp [doubleAt],hi]
    change 2 * (2*(2*b.val)) * d.val = 2*4*(b.val*d.val)
    ring
  have hlt : (b*d).val < (Rect.oriented d x i timeAxis).val := by
    rw [Rect.length_eq d hx i,hi,← Nat.mul_assoc 2 2 b.val]
    exact Nat.mul_lt_mul_of_pos_right
      (lt_mul_of_one_lt_left b.property (by decide : 1 < (2:ℕ)*2)) d.property
  rw [← Rect.partition_eq μ (b*d).val (b*d).property he (by decide) β]
  exact (Rect.partition_extend μ (Rect.sizes_mono d (grow x i) i)
    (Rect.oriented_space d (along_double x i)) hlt β 4 (by decide)).symm

theorem state (hx : cube 2 ≤ x) (hi : x i = 2*b.val) :
    Slice.State (Rect.prior g (Rect.oriented d x i) μ) (amplitude μ β d b x i) := by
  refine wave_state _ (kernel_symm μ β d b x i) (Seam.axis_strict μ β (b*d) _) ?_
  rw [original μ β d b x i hx hi]
  exact Rect.positive μ β _

theorem gap_eq (k : ℕ+) (hx : cube 2 ≤ x) (hi : x i = 2*b.val) :
    gap (Rect.logZ μ β d) k x i =
      -Real.log (purity (Rect.prior g (Rect.oriented d x i) μ) (amplitude μ β d b x i))
      - Real.log (k.val:ℝ) := by
  have hs := original μ β d b x i hx hi
  have hp := (Rect.positive μ β (Rect.oriented d x i)).trans_eq hs.symm
  unfold gap amplitude
  rw [Rect.orient_log μ β d x i, Rect.orient_log μ β d (doubleAt x i) i,
    wave_purity _ (kernel_symm μ β d b x i) (Seam.axis_strict μ β (b*d) _) hp,
    hs, doubled μ β d b x i hx hi,
    Real.log_div (Rect.positive μ β _).ne' (pow_pos (Rect.positive μ β _) 2).ne',
    Real.log_pow, Nat.cast_ofNat]
  ring

end Cluster
