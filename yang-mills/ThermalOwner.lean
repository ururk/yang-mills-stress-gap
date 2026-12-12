import ThermalAction

/-!
Assign each oriented lattice edge to one centered strip, taking the
left endpoint of the time interval and excluding its right endpoint.
-/
noncomputable section
namespace WilsonStrip
open YangMills YangMills.Wilson WilsonCut

variable {l : ℕ+} {H : ℕ} [NeZero H]

def center (l : ℕ+) (d : ℕ) (i : Fin H) : Site l :=
  Pi.single timeAxis (((2*i.val)*d : ℕ) : ZMod l.val)

def back (d : ℕ) (i : Fin H) (e : Site l × Axis) : Site l × Axis :=
  (e.1 - center l d i, e.2)

def owns (d : ℕ) (e : Site l × Axis) : Prop :=
  (e.1 timeAxis).val < d ∨ l.val - d ≤ (e.1 timeAxis).val

theorem center_next (d : ℕ) (hl : l.val = 2*H*d) (i : Fin H) :
    center l d (i+1) = center l d i + Pi.single timeAxis ((2*d : ℕ) : ZMod l.val) := by
  funext a
  by_cases ha : a = timeAxis
  · subst a
    simp only [center, Pi.add_apply, Pi.single_eq_same]
    rw [← Nat.cast_add, show 2*i.val*d + 2*d = 2*(i.val+1)*d by ring]
    cases H with
    | zero => exact Fin.elim0 i
    | succ m =>
      rw [Fin.val_add_one]
      split
      · next h =>
        subst i
        rw [Fin.val_last, ← hl, ZMod.natCast_self]
        simp
      · rfl
  · simp [center, ha]

private lemma owns_shift {m d : ℕ} [NeZero m] (hd : 0 < d) (hm : 2*d ≤ m)
    (x : ZMod m) :
    (x.val < d ∨ m - d ≤ x.val) ↔ (x + d).val < 2*d := by
  have hv := ZMod.val_natCast_of_lt (show d < m by omega)
  have hx := x.val_lt
  by_cases h : x.val + (d : ZMod m).val < m
  · rw [ZMod.val_add_of_lt h]
    omega
  · rw [ZMod.val_add_of_le (le_of_not_gt h)]
    omega

private lemma block_iff {m b i : ℕ} [NeZero m] (hb : 0 < b) (hi : (i+1)*b ≤ m)
    (x : ZMod m) :
    (x - ((i*b : ℕ) : ZMod m)).val < b ↔ x.val / b = i := by
  rw [Nat.add_mul, one_mul] at hi
  have hv := ZMod.val_natCast_of_lt (show i*b < m by omega)
  rw [Nat.div_eq_iff hb]
  constructor
  · intro h
    have he := ZMod.val_add_of_lt (a := x - ((i*b : ℕ) : ZMod m))
      (b := ((i*b : ℕ) : ZMod m)) (by omega)
    rw [sub_add_cancel] at he
    omega
  · intro h
    rw [ZMod.val_sub (show ((i*b : ℕ) : ZMod m).val ≤ x.val by omega)]
    omega

theorem unique_owner (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d) (e : Site l × Axis) :
    ∃! i : Fin H, owns d (back d i e) := by
  have hb : 0 < 2*d := by omega
  have hm : H*(2*d) = l.val := by rw [hl]; ring
  have hm' : 2*d ≤ l.val := by
    exact (Nat.le_mul_of_pos_left _ (NeZero.pos H)).trans_eq hm
  let x := e.1 timeAxis + (d : ZMod l.val)
  have hi : x.val / (2*d) < H :=
    (Nat.div_lt_iff_lt_mul hb).mpr (hm.symm ▸ x.val_lt)
  have iff_owner (i : Fin H) : owns d (back d i e) ↔ x.val / (2*d) = i.val := by
    have hbound : (i.val+1)*(2*d) ≤ l.val :=
      (Nat.mul_le_mul_right (2*d) i.isLt).trans_eq hm
    simp only [owns, back, center, Pi.sub_apply, Pi.single_eq_same]
    rw [owns_shift hd hm', ← block_iff hb hbound, show 2*i.val*d = i.val*(2*d) by ring]
    unfold x
    rw [sub_add_eq_add_sub]
  exact ⟨⟨_,hi⟩, (iff_owner _).mpr rfl, fun j hj => Fin.ext ((iff_owner j).mp hj).symm⟩

end WilsonStrip
