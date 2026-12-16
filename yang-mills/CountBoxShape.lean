import ThermalPressure
import RectBridge

/-! Shorten the ambient period in the unmarked kernel while preserving
both the strip width and all transverse periods. -/
noncomputable section
namespace Count
open Thermal YangMills WilsonStrip
open scoped WilsonCut

variable {g : GaugeGroup} {H t : ℕ}

def box (D : ℕ+) (H t : ℕ) : Rect.Size :=
  Rect.sizes D (fun a => if a = timeAxis then t else H)

theorem box_time (D : ℕ+) (H : ℕ) (ht : 1 ≤ t) :
    (box D H t timeAxis).val = 2*t*D.val := by simp [box,Rect.sizes,max_eq_left ht]

theorem box_space (D : ℕ+) (t : ℕ) (hH : 1 ≤ H) {a : Axis} (ha : a ≠ timeAxis) :
    (box D H t a).val = 2*H*D.val := by simp [box,Rect.sizes,ha,max_eq_left hH]

theorem box_buffer (C : WilsonFamily g) (N p : ℕ)
    (hp : (C.period p).val = 2*H) (ht : 1 ≤ t) (htH : t ≤ H) :
    let _ := C.probability
    let l := box (C.denominator N) H t
    Z C N p t = partition (Rect.prior g l C.haar)
      (Rect.axisKernel C.haar (C.beta N p) (C.denominator N) l) t := by
  let _ := C.probability
  let l := box (C.denominator N) H t
  let m : Rect.Size := fun _ => C.period p * C.denominator N
  have hs : Rect.Parallel l m := by
    intro a ha
    apply Subtype.ext
    change (box (C.denominator N) H t a).val = (C.period p * C.denominator N).val
    rw [box_space _ _ (ht.trans htH) ha]
    rw [PNat.mul_coe,hp]
  have he : l ≤ m := by
    intro a
    by_cases ha : a = timeAxis
    · subst a
      change (l timeAxis).val ≤ (C.period p * C.denominator N).val
      rw [box_time _ _ ht, PNat.mul_coe,hp]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htH)
    exact (hs a ha).le
  have hd : (C.denominator N).val < (l timeAxis).val := by
    rw [box_time _ _ ht]
    exact lt_mul_of_one_lt_left (C.denominator N).property (by omega)
  exact Rect.partition_extend C.haar he hs hd (C.beta N p) t ht

theorem box_eq_of_two (C : WilsonFamily g) (N p : ℕ)
    (hp : (C.period p).val = 2*H) (ht : 2 ≤ t) (htH : t ≤ H) :
    Z C N p t = Rect.normalizer C.haar (box (C.denominator N) H t) (C.beta N p) := by
  let _ := C.probability
  let _ := C.invariantHaar
  let _ : NeZero t := ⟨by omega⟩
  have ht' : 1 ≤ t := by omega
  exact (box_buffer C N p hp ht' htH).trans
    (Rect.partition_eq C.haar _ (C.denominator N).property (box_time _ _ ht') ht _)

end Count
