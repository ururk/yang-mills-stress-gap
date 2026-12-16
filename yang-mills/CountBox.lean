import CountBoxShape
import CountBoxOne

/-! A Wilson trace of t strips closes the time direction at length 2tD,
with all three spatial lengths retained at 2HD. -/
noncomputable section
namespace Count
open YangMills WilsonStrip
open scoped WilsonCut

theorem box_eq {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ) {H t : ℕ}
    (hp : (C.period p).val = 2*H) (ht : 1 ≤ t) (htH : t ≤ H) :
    Z C N p t = Rect.normalizer C.haar (box (C.denominator N) H t) (C.beta N p) := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    let _ := C.probability
    let _ := C.invariantHaar
    have hl := box_time (C.denominator N) H (t:=1) le_rfl
    rw [mul_one] at hl
    exact (box_buffer C N p hp le_rfl htH).trans
      (partition_one C.haar (C.denominator N).property hl (C.beta N p))
  exact box_eq_of_two C N p hp ht htH

end Count
