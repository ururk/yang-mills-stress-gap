import ClusterBase
import ClusterTrace
import RectBridge

/-! A trace estimate in the actual Wilson measure. It is one-sided
and requires no lower multiplicity bound on the next box. -/
noncomputable section
namespace Cluster
open Pressure MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut

theorem axis {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] (β : ℝ) (d k : ℕ+) {x : Box} (hx : cube 2 ≤ x) (i : Fin 4)
    {a : ℝ} (hd : |gap (Rect.logZ μ β d) k x i| ≤ a) (ha : factor k * a ≤ 1/10) :
    gap (Rect.logZ μ β d) k (doubleAt x i) i ≤ 8 * coeff k * a^2 := by
  have eZ := Rect.represent μ β d hx (le_refl _) (i := i) (fun _ _ => rfl)
  have eY := Rect.represent μ β d hx (grow x i) (along_double _ _)
  have eU := Rect.represent μ β d hx ((grow x i).trans (grow _ i)) (i:=i)
    (fun j hj => (along_double x i j hj).trans (along_double _ i j hj))
  rw [show doubleAt x i i = 2 * x i by simp [doubleAt]] at eY
  rw [show doubleAt (doubleAt x i) i i = 4*x i by simp [doubleAt]; omega] at eU
  refine scalar k (Rect.positive μ β (Rect.sizes d x)) (Rect.positive μ β (Rect.sizes d _))
    (Rect.positive μ β (Rect.sizes d _)) ?_ hd ha
  rw [eZ,eY,eU]
  exact trace _ k (Rect.axis_pos μ β d _) (lt_of_lt_of_le (by decide : 0 < 2) (hx i))

end Cluster
