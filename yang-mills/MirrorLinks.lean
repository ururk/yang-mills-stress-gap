import MirrorFace

/-! The cost of the plaquettes incident on one temporal link. -/
noncomputable section
namespace Mirror
open YangMills (GaugeGroup Axis Directions timeAxis)
open Seam (Face observable)
open scoped WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

def move (x : Rect.Site l) (v : g.image) (U : Rect.Configuration g l) :
    Rect.Configuration g l :=
  fun e => if e = (x,timeAxis) then v * U e else U e

abbrev touches (x : Rect.Site l) (p : Face l) : Prop :=
  p.2.val.2 = timeAxis ∧ (p.1 = x ∨ p.1 + Pi.single p.2.val.1 1 = x)

def localCost (x : Rect.Site l) (U : Rect.Configuration g l) : ℝ :=
  ∑ p : Face l, if touches x p then observable p U else 0

theorem localCost_cont (g : GaugeGroup) (x : Rect.Site l) :
    Continuous (localCost (g:=g) x) := by
  apply continuous_finsetSum
  intro p _
  split
  · exact Seam.observable_cont _ _
  · exact continuous_const

theorem face_nonneg (p : Face l) (U : Rect.Configuration g l) : 0 ≤ observable p U := by
  linarith only [(abs_le.mp (face_range p U)).1]

theorem localCost_nonneg (x : Rect.Site l) (U : Rect.Configuration g l) :
    0 ≤ localCost x U := by
  exact Finset.sum_nonneg fun p _ => ite_nonneg (face_nonneg p U) le_rfl

private theorem two_sites (P : Rect.Site l → Prop) [DecidablePred P]
    (a b : Rect.Site l) (ht : ∀ y, P y → y = a ∨ y = b) {z : ℝ} (hz : 0 ≤ z) :
    (∑ y, if P y then z else 0) ≤ 2*z := by
  calc
    _ ≤ ∑ y, ((if y = a then z else 0) + (if y = b then z else 0)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : P y
      · rw [if_pos hy]
        rcases ht y hy with ha|hb
        · rw [if_pos ha]
          exact le_add_of_nonneg_right (ite_nonneg hz le_rfl)
        · rw [if_pos hb]
          exact le_add_of_nonneg_left (ite_nonneg hz le_rfl)
      rw [if_neg hy]
      exact add_nonneg (ite_nonneg hz le_rfl) (ite_nonneg hz le_rfl)
    _ = _ := by rw [Finset.sum_add_distrib, two_mul]; simp

theorem localCost_sum (U : Rect.Configuration g l) :
    (∑ x, localCost x U) ≤ 2 * Rect.wilsonEnergy U := by
  change (∑ x, ∑ p : Face l, if touches x p then observable p U else 0) ≤
    2 * ∑ p : Face l, observable p U
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  exact two_sites (fun x => touches x p) p.1 (p.1 + Pi.single p.2.val.1 1)
    (fun _ h => h.2.imp Eq.symm Eq.symm) (face_nonneg p U)

/-- At most two sites per orientation can contribute to the cost of a link. -/
theorem touch_bound (x : Rect.Site l) {z : ℝ} (hz : 0 ≤ z) :
    (∑ p : Face l, if touches x p then z else 0) ≤ 12*z := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Directions, 2*z := by
      refine Finset.sum_le_sum fun d _ => ?_
      exact two_sites (fun y => touches x (y,d)) x (x - Pi.single d.val.1 1)
        (fun _ h => h.2.imp_right (fun he => eq_sub_of_add_eq he)) hz
    _ = _ := by
      have hc : Fintype.card Directions = 6 := by decide
      simp [hc]
      ring

theorem move_energy (x : Rect.Site l) (v : g.image) (U : Rect.Configuration g l) :
    Rect.wilsonEnergy (move x v U) - Rect.wilsonEnergy U =
      localCost x (move x v U) - localCost x U := by
  unfold Rect.wilsonEnergy localCost
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases ht : touches x p
  · rw [if_pos ht, if_pos ht]
    rfl
  rw [if_neg ht, if_neg ht, sub_self, sub_eq_zero]
  have ha : p.2.val.1 ≠ timeAxis := (p.2.property.trans_le (Fin.le_last _)).ne
  have hb : ¬ (p.1 = x ∧ p.2.val.2 = timeAxis) :=
    fun h => ht ⟨h.2, Or.inl h.1⟩
  have hc : ¬ (p.1 + Pi.single p.2.val.1 1 = x ∧ p.2.val.2 = timeAxis) :=
    fun h => ht ⟨h.2, Or.inr h.1⟩
  simp [Rect.plaquette, move, ha, hb, hc]

end Mirror
