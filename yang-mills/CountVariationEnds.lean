import CountVariationTransfer

/-! Telescoping only over distinct insertion sites leaves three exceptional
positions. The diagonal majorant is sampled at distances one and two. -/
noncomputable section
namespace Count
open Thermal Finset

variable {H : ℕ} [NeZero H]

private theorem cyclic_sum (G : ZMod H → ℝ) :
    (∑ x, |G x|) = ∑ n ∈ range H, |G (n:ZMod H)| := by
  symm
  refine sum_bij (fun n _ => (n:ZMod H)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb he
    exact (ZMod.val_natCast_of_lt (mem_range.mp ha)).symm.trans
      ((congrArg ZMod.val he).trans (ZMod.val_natCast_of_lt (mem_range.mp hb)))
  intro x _
  exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

theorem sum_endpoints (hH : 4 ≤ H) (G : ZMod H → ℝ) (h : ℕ → ℝ) {D B : ℝ}
    (hd₀ : |G 0| ≤ D) (hd₁ : |G 1| ≤ D) (hd₂ : |G ((H-1:ℕ):ZMod H)| ≤ D)
    (hb : (h 1-h 2) + (h (H-1)-h (H-2)) ≤ B)
    (hm : ∀ n, 1 ≤ n → n+3 ≤ H → |G ((n+1:ℕ):ZMod H)| ≤ curvature h n) :
    (∑ x, |G x|) ≤ 3*D+B := by
  have hs (m : ℕ) (he : m+3 ≤ H) :
      (∑ n ∈ range (m+2), |G (n:ZMod H)|) ≤
        D+D+(h 1-h 2)-(h (m+1)-h (m+2)) := by
    induction m with
    | zero =>
      norm_num [sum_range_succ]
      linarith only [hd₀, hd₁]
    | succ m ih =>
      have hl := ih (by omega)
      have hr := hm (m+1) (by omega) he
      unfold curvature at hr
      rw [sum_range_succ]
      linarith only [hl, hr]
  have ht := hs (H-3) (by omega)
  rw [show H-3+2=H-1 by omega,show H-3+1=H-2 by omega] at ht
  have hu := sum_range_succ (fun n : ℕ => |G (n:ZMod H)|) (H-1)
  rw [show H-1+1=H by omega] at hu
  rw [cyclic_sum, hu]
  linarith only [ht,hd₂,hb]

theorem mass_endpoints (hH : 4 ≤ H) (G : ZMod H → ℝ) (h : ℕ → ℝ) {D B : ℝ}
    (hd : ∀ x, |G x| ≤ D) (hb : (h 1-h 2) + (h (H-1)-h (H-2)) ≤ B)
    (hm : ∀ n, 1 ≤ n → n+3 ≤ H → |G ((n+1:ℕ):ZMod H)| ≤ curvature h n) :
    (∑ x, ∑ y, G (y-x)^2) ≤ (H:ℝ)*(3*D+B)^2 := by
  rw [mass_rows]
  exact mul_le_mul_of_nonneg_left
    (squares (sum_endpoints hH G h (hd _) (hd _) (hd _) hb hm)) (Nat.cast_nonneg _)

end Count
