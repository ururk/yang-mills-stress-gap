import ChessBase

/-! Reflect a cell through the time-zero plane or its analogue in
another direction. Each copied pattern repeats its chosen half. -/
noncomputable section
namespace Chess
open YangMills (Axis timeAxis GaugeGroup)
open scoped Classical WilsonCut

variable {l : Rect.Size} {g : GaugeGroup}

theorem twice (a : Axis) (x : Rect.Site l) : reverse a (reverse a x) = x := by
  funext c
  by_cases hc : c = a
  · subst c
    simp only [reverse,Function.update_self]
    abel
  · simp [reverse,hc]

theorem other {a : Axis} (hl : Even (l a).val) (x : Rect.Site l) :
    side a (reverse a x) ↔ ¬ side a x := by
  have hx := (x a).val_lt
  obtain ⟨n,hn⟩ := hl
  simp only [side, reverse, Function.update_self, Rect.shifted_val]
  omega

theorem partition {a : Axis} (hl : Even (l a).val) (F : Rect.Site l → ℝ) :
    ∑ x, F x = ∑ x, if side a x then F x + F (reverse a x) else 0 := by
  let R : Equiv.Perm (Rect.Site l) := ⟨reverse a,reverse a,twice a,twice a⟩
  let H (x : Rect.Site l) := if side a x then F (reverse a x) else 0
  have he : ∑ x, H (reverse a x) = ∑ x, H x := Equiv.sum_comp R H
  calc
    _ = ∑ x, ((if side a x then F x else 0) + H (reverse a x)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : side a x <;> simp [H,other hl,twice,hx]
    _ = _ := by
      rw [Finset.sum_add_distrib,he,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : side a x <;> simp [H,hx]

theorem copied {a : Axis} (hl : Even (l a).val) (s : Pattern l)
    {x : Rect.Site l} (hx : side a x) :
    copy a true s x = s x ∧ copy a true s (reverse a x) = s x ∧
    copy a false s x = s (reverse a x) ∧ copy a false s (reverse a x) = s (reverse a x) := by
  simp [copy,other hl,hx,twice]

theorem count_copy {a : Axis} (hl : Even (l a).val) (s : Pattern l) :
    2 * count s = count (copy a true s) + count (copy a false s) := by
  have hc (u : Pattern l) : count u = ∑ x : Rect.Site l, if side a x then
      (if u x then (1:ℝ) else 0) + (if u (reverse a x) then (1:ℝ) else 0) else 0 :=
    partition hl _
  rw [hc,hc,hc,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : side a x
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := copied hl s hx
    simp only [hx,if_true,h₁,h₂,h₃,h₄]
    ring
  simp [hx]

end Chess
