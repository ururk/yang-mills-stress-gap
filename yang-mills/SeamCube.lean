import ScaleUnits

/-! Summing the four one-axis costs along a path from a cube to its double. -/

namespace Seam
open Pressure

def step (t : ℕ) (i : Fin 4) : Box := fun j => if j < i then 2*t else t

lemma step_ge (t : ℕ) (i : Fin 4) : cube t ≤ step t i := by
  intro j
  unfold step cube
  split
  · exact Nat.le_mul_of_pos_left t (by decide : 0 < 2)
  exact le_rfl

lemma step_le (t : ℕ) (i : Fin 4) : step t i ≤ cube (2*t) := by
  intro j
  unfold step cube
  split
  · exact le_rfl
  exact Nat.le_mul_of_pos_left t (by decide : 0 < 2)

lemma step_current (t : ℕ) (i : Fin 4) : step t i i = t := by simp [step]

theorem telescope (f : Box → ℝ) (t : ℕ) (D : ℝ)
    (h : ∀ i : Fin 4, 2*f (step t i) - f (doubleAt (step t i) i) ≤ D) :
    test f t ≤ 15*D := by
  have e₀ : step t 0 = cube t := by funext j; fin_cases j <;> rfl
  have e₁ : doubleAt (step t 0) 0 = step t 1 := by funext j; fin_cases j <;> rfl
  have e₂ : doubleAt (step t 1) 1 = step t 2 := by funext j; fin_cases j <;> rfl
  have e₃ : doubleAt (step t 2) 2 = step t 3 := by funext j; fin_cases j <;> rfl
  have e₄ : doubleAt (step t 3) 3 = cube (2*t) := by funext j; fin_cases j <;> rfl
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  rw [e₁, e₀] at h₀
  rw [e₂] at h₁
  rw [e₃] at h₂
  rw [e₄] at h₃
  unfold test
  linarith only [h₀, h₁, h₂, h₃]

theorem cube_bound (f : Box → ℝ) {t : ℕ} (_ht : 2 ≤ t)
    (h : ∀ (x : Box) (i : Fin 4), cube t ≤ x → x ≤ cube (2*t) → x i = t →
      2 * f x - f (doubleAt x i) ≤ 1/15000) : test f t ≤ 1/1000 := by
  apply (telescope f t (1/15000) fun i =>
    h _ i (step_ge t i) (step_le t i) (step_current t i)).trans
  norm_num

end Seam
