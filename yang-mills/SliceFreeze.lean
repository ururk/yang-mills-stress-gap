import SlicePins
import MirrorHaar

/-! Prescribe two sets of spatial link values on opposite time sections. -/
noncomputable section
namespace Slice
open MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

/-- At a physical edge, read the prescribed value on the far section first,
then the near section. The two families are disjoint for opposite slices. -/
def freeze (h : ℕ+) (s t : Finset (Rect.Edge l)) (z : Pair (Rect.Edge l) g.image)
    (U : Rect.Configuration g l) : Rect.Configuration g l :=
  fun e => if Rect.back h.val (1 : Fin 2) e ∈ s then z.1 (Rect.back h.val (1 : Fin 2) e)
    else if e ∈ t then z.2 e else U e

theorem freeze_cont (h : ℕ+) (s t : Finset (Rect.Edge l)) :
    Continuous (Function.uncurry (freeze (g:=g) h s t)) := by
  apply continuous_pi
  intro e
  simp only [Function.uncurry, freeze]
  split_ifs <;> fun_prop

end Slice
