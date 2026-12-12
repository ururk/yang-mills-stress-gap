import SliceEnumeration

/-! The number of spatial links on each boundary grows cubically.
A fixed exponential estimate eventually beats the reciprocal count. -/
namespace Slice
open Filter
open YangMills (Axis timeAxis)

theorem boundary_card_eq (h : ℕ+) (i : Fin 4) :
    (boundary h i).card = 192 * 2^i.val * h.val^3 := by
  have he : (∏ a : Axis, (shape h i a).val) =
      ∏ a : Axis, (Rect.sizes h (Seam.step 2 i) a).val :=
    Equiv.prod_comp (Equiv.swap timeAxis i) (fun a => (Rect.sizes h (Seam.step 2 i) a).val)
  have hh : 0 < 4*h.val := Nat.mul_pos (by decide) h.property
  apply Nat.eq_of_mul_eq_mul_right hh
  refine (boundary_card h i).trans ?_
  unfold Rect.Site
  rw [Fintype.card_pi]
  simp only [ZMod.card, he]
  fin_cases i <;> simp +decide [Fin.prod_univ_four, Rect.sizes, Seam.step] <;> ring

theorem boundary_card_le (h : ℕ+) (i : Fin 4) :
    (boundary h i).card ≤ 1536 * h.val^3 := by
  rw [boundary_card_eq]
  exact Nat.mul_le_mul_right _ (by fin_cases i <;> decide)

theorem scale {C q : ℝ} (hC : 0 ≤ C) (hq : 0 < q) (hq' : q < 1) :
    ∃ H : ℕ, ∀ h : ℕ+, H ≤ h.val → ∀ i : Fin 4,
      C * q^(2*h.val-2) ≤ 1/(250*((boundary h i).card:ℝ)) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 3
    (show |q| < 1 by rwa [abs_of_pos hq])).const_mul (250 * 1536 * C)
  rw [mul_zero] at ht
  obtain ⟨H,hH⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max H 2, fun h hh i => ?_⟩
  have h₂ := (max_le_iff.mp hh).2
  have hpos : 0 < ((boundary h i).card:ℝ) := by
    rw [boundary_card_eq]
    have := h.property
    positivity
  have hb : ((boundary h i).card:ℝ) ≤ 1536 * (h.val:ℝ)^3 := by
    exact_mod_cast boundary_card_le h i
  have hp := pow_le_pow_of_le_one hq.le hq'.le (show h.val ≤ 2*h.val-2 by omega)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ C * q^h.val * (250 * (1536 * (h.val:ℝ)^3)) := by gcongr
    _ = 250 * 1536 * C * ((h.val:ℝ)^3 * q^h.val) := by ring
    _ ≤ 1 := (hH h.val (max_le_iff.mp hh).1).le

end Slice
