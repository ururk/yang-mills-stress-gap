import ChessEmbed
import ChessProbe

/-! Projection of every vertex of the probe plaquette onto the two
embedding coordinates stays in the closed unit grid cell. Equal parities
then rule out any contact between probes from distinct cells. -/
namespace Chess
open Slice
open YangMills (Axis timeAxis)

variable (h : ℕ+) (i : Fin 4) (d : Bool × Bool)

private theorem vertex_bounds (p : Grid (2*h.val)) (y : Rect.Site (shape h i))
    (hy : y ∈ vertices (place h i d p) (axis d)) :
    p.1.val ≤ (y 1).val ∧ (y 1).val ≤ p.1.val + 1 ∧
    h.val + p.2.val ≤ (y timeAxis).val ∧ (y timeAxis).val ≤ h.val + p.2.val + 1 := by
  have h0 := place_bounds h i d p _ (Or.inl rfl)
  have h1 := place_bounds h i d p _ (Or.inr rfl)
  simp only [vertices,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact h0
  · simpa [show (1:Axis) ≠ 0 by decide,show timeAxis ≠ 0 by decide] using h0
  · exact h1
  · rw [add_right_comm]
    simpa [show (1:Axis) ≠ 0 by decide,show timeAxis ≠ 0 by decide] using h1

theorem place_disjoint {p q : Grid (2*h.val)} (hne : p ≠ q) (hc : color p = color q) :
    Disjoint (vertices (place h i d p) (axis d)) (vertices (place h i d q) (axis d)) := by
  apply Finset.disjoint_left.mpr
  intro y hp hq
  have h₁ := vertex_bounds h i d p y hp
  have h₂ := vertex_bounds h i d q y hq
  simp [color] at hc
  exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

end Chess
