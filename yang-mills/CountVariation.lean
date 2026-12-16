import CountBase

/-! On a periodic row, a second-difference majorant sums to zero.
Only the exceptional positions can contribute to the variation bound. -/
noncomputable section
namespace Count
open Finset

variable {H : ℕ} [NeZero H]

def lap (g : ZMod H → ℝ) (x : ZMod H) :=
  (g x - g (x+1)) - (g (x-1) - g x)

theorem sum_lap (g : ZMod H → ℝ) : (∑ x, lap g x) = 0 := by
  have hs (a : ZMod H) : (∑ x, g (x+a)) = ∑ x, g x :=
    Equiv.sum_comp (Equiv.addRight a) g
  simp only [lap, sub_eq_add_neg (G:=ZMod H), sum_sub_distrib, hs, sub_self]

omit [NeZero H] in
theorem abs_lap {g : ZMod H → ℝ} {A : ℝ} (hg : ∀ x, |g x| ≤ A) (x : ZMod H) :
    |lap g x| ≤ 4*A := by
  have hm := abs_le.mp (hg (x-1))
  have hx := abs_le.mp (hg x)
  have hp := abs_le.mp (hg (x+1))
  unfold lap
  apply abs_le.mpr
  constructor <;> linarith

theorem exceptional (G g h : ZMod H → ℝ) (D : Finset (ZMod H)) {A B : ℝ}
    (hg : ∀ x, |g x| ≤ A) (hh : ∀ x, |h x| ≤ B)
    (he : ∀ x, G x = lap g x) (hm : ∀ x, x ∉ D → |G x| ≤ -lap h x) :
    (∑ x, |G x|) ≤ (D.card:ℝ) * (4*(A+B)) := by
  have hp (x : ZMod H) : |G x| + lap h x ≤ if x ∈ D then 4*(A+B) else 0 := by
    split
    · rw [he]
      exact (add_le_add (abs_lap hg x) ((le_abs_self _).trans (abs_lap hh x))).trans_eq
        (by ring)
    · next hn => linarith only [hm x hn]
  have hs := sum_le_sum (s:=univ) fun x _ => hp x
  rw [sum_add_distrib, sum_lap, add_zero, ← sum_filter] at hs
  simpa using hs

theorem squares {G : ZMod H → ℝ} {D : ℝ} (hd : (∑ x, |G x|) ≤ D) :
    (∑ x, G x ^ 2) ≤ D^2 := by
  have h := sum_sq_le_sq_sum_of_nonneg (s:=univ) (f:=fun x => |G x|) (fun x _ => abs_nonneg _)
  simp only [sq_abs] at h
  exact h.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hd 2)

theorem variation (G g h : ZMod H → ℝ) {A B : ℝ} (hg : ∀ x, |g x| ≤ A)
    (hh : ∀ x, |h x| ≤ B) (he : ∀ x, G x = lap g x)
    (hm : ∀ x, x ≠ 0 → |G x| ≤ -lap h x) :
    (∑ x, G x ^ 2) ≤ 16*(A+B)^2 := by
  have h₁ := exceptional G g h {0} hg hh he (by simpa using hm)
  rw [card_singleton, Nat.cast_one, one_mul] at h₁
  exact (squares h₁).trans_eq (by ring)

theorem mass_rows (G : ZMod H → ℝ) :
    (∑ x, ∑ y, G (y-x)^2) = (H:ℝ)*(∑ y, G y ^ 2) := by
  have hs (x : ZMod H) : (∑ y, G (y-x)^2) = ∑ y, G y ^ 2 := by
    simp only [sub_eq_add_neg]
    exact Equiv.sum_comp (Equiv.addRight (-x)) (fun y => G y ^ 2)
  simp only [hs, sum_const, card_univ, ZMod.card, nsmul_eq_mul]

theorem mass_variation (G g h : ZMod H → ℝ) {A B : ℝ} (hg : ∀ x, |g x| ≤ A)
    (hh : ∀ x, |h x| ≤ B) (he : ∀ x, G x = lap g x)
    (hm : ∀ x, x ≠ 0 → |G x| ≤ -lap h x) :
    (∑ x, ∑ y, G (y-x)^2) ≤ (H:ℝ)*(16*(A+B)^2) := by
  rw [mass_rows]
  exact mul_le_mul_of_nonneg_left (variation G g h hg hh he hm) (Nat.cast_nonneg H)

end Count
