import BondMasks
import BondWitness

/-! The complement of the odd projection is an explicit sum of
exchange-invariant functions. The components can have either sign. -/
noncomputable section
namespace Bond
open Slice
open scoped Classical WilsonCut

private theorem attain_aux {E X : Type} [Fintype E] [TopologicalSpace X] (A B : E → Prop)
    (hab : ∀ e, B e → ¬ A e) (d : Pair E X → ℝ) (hd : Continuous d) :
    ∃ (I : Type) (_ : Fintype I) (u : I → Pair E X → ℝ),
      (∀ j, Continuous (u j) ∧ ∃ P : E → Prop,
        ((∀ e, A e → P e) ∧ (∀ e, B e → ¬ P e)) ∧ ∀ z, u j (flipAt P z) = u j z) ∧
      ∀ z, d z - (∑ j, u j z) = project A B d z := by
  let n : ℝ := Fintype.card (Mask E)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let a (z : Pair E X) := (d z + d (flipAt A z)) / 2
  let b (s : Mask E) (z : Pair E X) :=
    ((d z - d (flipAt A z)) - (d (flipAt (bulk A B s) z) - d (flipAt (full A B s) z))) /
      (2 * n)
  let u : Option (Mask E) → Pair E X → ℝ
    | none => a
    | some s => b s
  refine ⟨Option (Mask E), inferInstance, u, ?_, ?_⟩
  · rintro (_|s)
    · refine ⟨(hd.add (hd.comp (flip_cont A))).div_const 2, A, ⟨fun _ h => h,hab⟩,?_⟩
      intro z
      change a (flipAt A z) = a z
      unfold a
      rw [flip_invol, add_comm]
    · have hc : Continuous (b s) :=
        ((hd.sub (hd.comp (flip_cont A))).sub ((hd.comp (flip_cont (bulk A B s))).sub
          (hd.comp (flip_cont (full A B s))))).div_const _
      refine ⟨hc, full A B s, ⟨fun _ h => Or.inl h, ?_⟩, ?_⟩
      · intro e he
        exact fun h => h.elim (hab e he) (fun hs => hs.2.1 he)
      · intro z
        have h₁ : flipAt A (flipAt (full A B s) z) = flipAt (bulk A B s) z := by
          rw [flip_full, flip_invol]
        have h₂ : flipAt (bulk A B s) (flipAt (full A B s) z) = flipAt A z := by
          rw [flip_full, flip_comm (bulk A B s) A, flip_invol]
        change b s (flipAt (full A B s) z) = b s z
        unfold b
        rw [h₁, h₂, flip_invol]
        ring
  · intro z
    rw [Fintype.sum_option]
    change d z - (a z + ∑ s, b s z) = _
    unfold a b project
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    dsimp only [n] at hn ⊢
    field_simp
    ring

theorem attain {g : YangMills.GaugeGroup} {l : Rect.Size} (h : ℕ+)
    (d : Twins g l → ℝ) (hd : Continuous d) :
    ∃ (I : Type) (_ : Fintype I) (u : I → Twins g l → ℝ),
      (∀ j, Piecewise h (u j)) ∧
      ∀ z, d z - (∑ j, u j z) = project (level (3*h.val)) (level h.val) d z := by
  refine attain_aux (level (3*h.val)) (level h.val) ?_ d hd
  intro e he he'
  have ht : h.val < 3*h.val := lt_mul_of_one_lt_left h.property (by decide)
  exact ht.ne (he.symm.trans he')

end Bond
