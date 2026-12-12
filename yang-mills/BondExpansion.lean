import BondBase

/-! The weight of all expansions containing a prescribed set of bonds
admits a product bound. A finite union bound handles arbitrary witnesses
for the failure of separation. -/
noncomputable section
namespace Bond

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {c : ℝ}

theorem piece_nonneg (hc : 0 ≤ c) (hw : ∀ p, c ≤ w p ∧ w p ≤ 1) (s : Finset I) :
    0 ≤ piece w c s := by
  refine Finset.prod_nonneg fun p _ => ?_
  split
  · exact sub_nonneg.mpr (hw p).1
  · exact hc

private theorem expand (f g : I → ℝ) :
    (∑ s : Finset I, ∏ p : I, if p ∈ s then f p else g p) = ∏ p, (f p + g p) := by
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.prod_mul_prod_compl s]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (Finset.prod_congr rfl ?_)
  · exact fun p hp => if_pos hp
  · exact fun p hp => if_neg (Finset.mem_compl.mp hp)

theorem sum_piece (w : I → ℝ) (c : ℝ) :
    (∑ s : Finset I, piece w c s) = ∏ p, w p := by
  unfold piece
  rw [expand (fun p => w p - c) (fun _ => c)]
  simp only [sub_add_cancel]

theorem sum_forced (w : I → ℝ) (c : ℝ) (r : Finset I) :
    (∑ s : Finset I, if r ⊆ s then piece w c s else 0) =
      ∏ p : I, if p ∈ r then w p - c else w p := by
  let g (p : I) := if p ∈ r then (0:ℝ) else c
  calc
    _ = ∑ s : Finset I, ∏ p : I, if p ∈ s then w p - c else g p := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : r ⊆ s
      · rw [if_pos h]
        refine Finset.prod_congr rfl fun p _ => ?_
        by_cases hp : p ∈ s
        · simp only [if_pos hp]
        · simp only [if_neg hp, g, if_neg (mt (@h p) hp)]
      · rw [if_neg h]
        obtain ⟨p, hp, hp'⟩ := Finset.not_subset.mp h
        exact (Finset.prod_eq_zero (Finset.mem_univ p) (by simp only [if_neg hp', g, if_pos hp])).symm
    _ = _ := by
      rw [expand (fun p => w p - c) g]
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases hp : p ∈ r <;> simp [g, hp]

theorem forced_bound (hc : 0 ≤ c) (hw : ∀ p, c ≤ w p ∧ w p ≤ 1) (r : Finset I) :
    (∑ s : Finset I, if r ⊆ s then piece w c s else 0) ≤
      (1-c)^r.card * ∏ p, w p := by
  rw [sum_forced]
  have hh : (1-c)^r.card = ∏ p : I, if p ∈ r then 1-c else 1 := by
    rw [Fintype.prod_ite_mem r (fun _ => 1-c), Finset.prod_const]
  rw [hh, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p _
    split
    · exact sub_nonneg.mpr (hw p).1
    · exact hc.trans (hw p).1
  · intro p _
    by_cases hp : p ∈ r
    · simp only [if_pos hp]
      linarith only [mul_le_of_le_one_right hc (hw p).2]
    · simp [hp]

theorem good_bound (hc : 0 ≤ c) (hw : ∀ p, c ≤ w p ∧ w p ≤ 1)
    (G : Finset I → Prop) [DecidablePred G] (R : Finset (Finset I)) {n : ℕ}
    (hR : ∀ s, ¬ G s → ∃ r ∈ R, r ⊆ s) (hn : ∀ r ∈ R, r.card = n) :
    (1 - (R.card:ℝ) * (1-c)^n) * (∏ p, w p) ≤ ∑ s ∈ Finset.univ.filter G, piece w c s := by
  let F (s r : Finset I) := if r ⊆ s then piece w c s else 0
  have h₁ (s : Finset I) :
      piece w c s ≤ (if G s then piece w c s else 0) + ∑ r ∈ R, F s r := by
    have hnn (r : Finset I) (_ : r ∈ R) : 0 ≤ F s r := by
      unfold F
      split
      · exact piece_nonneg hc hw s
      · exact le_rfl
    by_cases hs : G s
    · rw [if_pos hs]
      exact le_add_of_nonneg_right (Finset.sum_nonneg hnn)
    · rw [if_neg hs, zero_add]
      obtain ⟨r, hr, hrs⟩ := hR s hs
      exact (show piece w c s = F s r from (if_pos hrs).symm).trans_le (Finset.single_le_sum hnn hr)
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) fun s _ => h₁ s
  rw [sum_piece, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_comm] at h₂
  have h₃ : (∑ r ∈ R, ∑ s : Finset I, F s r) ≤
      (R.card:ℝ) * ((1-c)^n * ∏ p, w p) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun r hr => by simpa only [hn r hr] using forced_bound hc hw r
  linarith only [h₂,h₃]

end Bond
