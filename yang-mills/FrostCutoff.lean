import FrostBase

/-! A logarithmic cutoff with total exponential error at most the
reciprocal of the number of plaquettes. -/
noncomputable section
namespace Frost
open YangMills (Axis Directions timeAxis)

def cutoff (l : Rect.Size) : ℕ :=
  ⌈(2:ℝ) * Real.log (Fintype.card (Seam.Face l):ℝ)⌉₊ + 1

theorem cutoff_pos (l : Rect.Size) : 1 ≤ cutoff l := by
  unfold cutoff
  omega

theorem cutoff_small (l : Rect.Size) :
    (Fintype.card (Seam.Face l):ℝ) * Real.exp (-(cutoff l : ℝ)) ≤
      1 / (Fintype.card (Seam.Face l):ℝ) := by
  let m := (Fintype.card (Seam.Face l):ℝ)
  have hm : 0 < m := by
    let _ : Nonempty Directions := ⟨⟨(0,1),by decide⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hc : 2 * Real.log m ≤ (cutoff l:ℝ) := by
    change 2 * Real.log m ≤ ((⌈2 * Real.log m⌉₊ + 1 : ℕ):ℝ)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  calc
    _ ≤ m * Real.exp (-(2 * Real.log m)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hc)) hm.le
    _ = 1 / m := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hm]
      field_simp

private theorem cube_side (t : ℕ) (ht : 2 ≤ t) (a : Axis) :
    (Rect.sizes 1 (Pressure.cube t) a).val = 2*t := by
  simp [Rect.sizes, Pressure.cube, max_eq_left (by omega : 1 ≤ t)]

theorem cube_faces (t : ℕ) (ht : 2 ≤ t) :
    Fintype.card (Seam.Face (Rect.sizes 1 (Pressure.cube t))) = 6 * (2*t)^4 := by
  rw [Fintype.card_prod, Fintype.card_pi, show Fintype.card Directions = 6 by decide,
    Nat.mul_comm _ 6]
  simp only [ZMod.card, cube_side t ht, Finset.prod_const, Finset.card_univ,
    show Fintype.card Axis = 4 from Fintype.card_fin 4]

theorem cube_scale (t : ℕ) (ht : 2 ≤ t) :
    let l := Rect.sizes 1 (Pressure.cube t)
    (∀ a, Even (l a).val) ∧ (l timeAxis).val = 2*t ∧
      (t:ℝ) ≤ (Fintype.card (Seam.Face l):ℝ) := by
  refine ⟨fun a => ?_, cube_side t ht timeAxis, ?_⟩
  · rw [cube_side t ht a]
    exact even_two_mul _
  · rw [cube_faces t ht, Nat.cast_le]
    have hle : 2*t ≤ (2*t)^4 := le_self_pow₀ (by omega) (by decide)
    omega

theorem cutoff_cube (t : ℕ) (ht : 2 ≤ t) :
    (cutoff (Rect.sizes 1 (Pressure.cube t)) : ℝ) ≤
      2 + 2*Real.log (6*(2*t:ℝ)^4) := by
  have hm : 1 ≤ (6*(2*t:ℝ)^4) := by
    exact_mod_cast (show 1 ≤ 6*(2*t:ℕ)^4 by
      have : 0 < t := by omega
      change 0 < 6*(2*t:ℕ)^4
      positivity)
  have hn := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.log_nonneg hm))
  rw [cutoff, cube_faces t ht]
  push_cast
  linarith only [hn]

end Frost
