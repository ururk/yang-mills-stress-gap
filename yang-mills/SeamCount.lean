import RectHalves

/-! The reflected half-weights distribute every face among the strips.
Translation invariance makes the total independent of the strip index. -/

noncomputable section
namespace Seam
open YangMills

abbrev Face (l : Rect.Size) := Rect.Site l × Directions

variable {l : Rect.Size} {H : ℕ}

def share (d : ℕ) (i : Fin H) (p : Face l) : ℝ :=
  Rect.weight d (Rect.back d i (p.1,p.2.val.2)) +
    Rect.weight d (Rect.mirror (Rect.back d i (p.1,p.2.val.2)))

theorem share_nonneg (d : ℕ) (i : Fin H) (p : Face l) : 0 ≤ share d i p := by
  have h (e : Rect.Site l × Axis) : 0 ≤ Rect.weight d e := by
    unfold Rect.weight
    split_ifs <;> norm_num
  exact add_nonneg (h _) (h _)

private theorem equal_totals (d : ℕ) (i j : Fin H) :
    (∑ p : Face l, share d i p) = ∑ p : Face l, share d j p := by
  refine Fintype.sum_equiv
    ((Equiv.addRight (Rect.center l d j - Rect.center l d i)).prodCongr
      (Equiv.refl Directions)) _ _ ?_
  rintro ⟨x,a⟩
  have he : x + (Rect.center l d j - Rect.center l d i) - Rect.center l d j =
      x - Rect.center l d i := by abel
  simp [share, Rect.back, he]

theorem total [NeZero H] (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d)
    (hH : 2 ≤ H) (i : Fin H) :
    (∑ p : Face l, share d i p) = 6 * (Fintype.card (Rect.Site l) : ℝ) / H := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne H)), mul_comm]
  calc
    _ = ∑ _j : Fin H, ∑ p : Face l, share d i p := by simp
    _ = ∑ j : Fin H, ∑ p : Face l, share d j p :=
      Finset.sum_congr rfl fun j _ => equal_totals d i j
    _ = ∑ _p : Face l, (1 : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Rect.unity d hd hl hH (p.1,p.2.val.2)
    _ = _ := by
      have hc : Fintype.card Directions = 6 := by decide
      simp [Face, Fintype.card_prod, hc, mul_comm]

end Seam
