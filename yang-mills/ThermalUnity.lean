import ThermalOwner

/-!
Partition of the Wilson action into centered strips. Assign each spatial
boundary face to one strip first. The two half weights then give a
telescoping correction around the periodic time direction.
-/
noncomputable section
namespace WilsonStrip
open YangMills YangMills.Wilson WilsonCut
open scoped Classical

variable {l : ℕ+} {H : ℕ} [NeZero H]

private def endpoint (t : ℕ) (e : Site l × Axis) : ℝ :=
  if e.2 ≠ timeAxis ∧ (e.1 timeAxis).val = t then 1/2 else 0

private lemma split_weight (d : ℕ) (hd : 0 < d) (h : 2*d < l.val) (e : Site l × Axis) :
    weight d e + weight d (mirror e) =
      (if owns d e then 1 else 0) + endpoint d e - endpoint (l.val-d) e := by
  obtain ⟨x,a⟩ := e
  have hx := (x timeAxis).val_lt
  by_cases ha : a = timeAxis
  · subst a
    by_cases ht : owns d (x,timeAxis)
    all_goals
      simp only [ht, if_true, if_false]
      simp only [owns] at ht
      simp only [weight, active, mirror, if_true, Pi.sub_apply, Pi.single_eq_same,
        timeMirror, shifted_val, endpoint, ne_eq, not_true_eq_false, and_false,
        false_and, or_false, if_false, add_zero, sub_zero]
      split_ifs <;> first | omega | norm_num
  · by_cases hz : x timeAxis = 0
    · simp [weight, active, mirror, ha, timeMirror, hz, endpoint, owns, hd,
        hd.ne, show 0 ≠ l.val - d by omega]
      norm_num
    · have hp := mt (ZMod.val_eq_zero _).mp hz
      by_cases ht : owns d (x,a)
      all_goals
        simp only [ht, if_true, if_false]
        simp only [owns] at ht
        simp only [weight, active, mirror, ha, if_false, if_true, timeMirror,
          ZMod.neg_val, hz, endpoint, ne_eq, not_false_eq_true, and_true, true_and]
        split_ifs <;> first | omega | norm_num

private lemma shift_endpoint (d : ℕ) (hd : 0 < d) (h : 2*d < l.val) (x : ZMod l.val) :
    (x - ((2*d : ℕ) : ZMod l.val)).val = l.val - d ↔ x.val = d := by
  have hv := ZMod.val_natCast_of_lt (show d < l.val by omega)
  have hn : (d : ZMod l.val) ≠ 0 := by
    intro hz
    rw [hz, ZMod.val_zero] at hv
    omega
  have hm : (-(d : ZMod l.val)).val = l.val - d := by
    rw [ZMod.neg_val, if_neg hn, hv]
  rw [← hm, (ZMod.val_injective l.val).eq_iff, sub_eq_iff_eq_add]
  have e : -(d : ZMod l.val) + ((2*d : ℕ) : ZMod l.val) = (d : ZMod l.val) := by
    push_cast
    ring
  rw [e, ← (ZMod.val_injective l.val).eq_iff, hv]

private lemma endpoint_next (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d)
    (h : 2*d < l.val) (e : Site l × Axis) (i : Fin H) :
    endpoint (l.val-d) (back d (i+1) e) = endpoint d (back d i e) := by
  simp only [endpoint, back, center_next d hl, sub_add_eq_sub_sub, Pi.sub_apply,
    Pi.single_eq_same, shift_endpoint d hd h]
  rfl

theorem unity (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d) (hH : 2 ≤ H)
    (e : Site l × Axis) :
    (∑ i : Fin H, (weight d (back d i e) + weight d (mirror (back d i e)))) = 1 := by
  have h : 2*d < l.val := by
    have := Nat.mul_le_mul_right d (show 4 ≤ 2*H by omega)
    omega
  have he : (∑ i : Fin H, endpoint d (back d i e)) =
      ∑ i : Fin H, endpoint (l.val-d) (back d i e) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => (endpoint_next d hd hl h e i).symm
  simp only [split_weight d hd h, Finset.sum_sub_distrib, Finset.sum_add_distrib, he,
    add_sub_cancel_right]
  obtain ⟨i,hi,hu⟩ := unique_owner d hd hl e
  rw [Finset.sum_eq_single i]
  · rw [if_pos hi]
  · exact fun j _ hj => if_neg fun h' => hj (hu j h')
  · simp

end WilsonStrip
