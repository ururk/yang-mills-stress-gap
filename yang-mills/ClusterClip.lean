import PressureSeed

/-! A pressure law on a finite range of lengths can be used with
the existing doubling and interpolation theorems by clipping all axes. -/
noncomputable section
namespace Cluster
open Pressure

def clip (b : ℕ) (x : Box) : Box := fun i => min (x i) b

theorem clip_eq {b : ℕ} {x : Box} (hx : x ≤ cube b) : clip b x = x :=
  funext fun i => min_eq_left (hx i)

theorem clip_le (b : ℕ) (x : Box) : clip b x ≤ cube b := fun _ => min_le_right _ _

theorem clip_min {b : ℕ} (hb : 2 ≤ b) {x : Box} (hx : cube 2 ≤ x) :
    cube 2 ≤ clip b x := fun i => le_min (hx i) hb

theorem clip_mono (b : ℕ) {x y : Box} (h : x ≤ y) : clip b x ≤ clip b y :=
  fun i => min_le_min (h i) le_rfl

theorem vol_mono {x y : Box} (h : x ≤ y) : vol x ≤ vol y :=
  Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => Nat.cast_le.mpr (h i))

theorem vol_double (x : Box) (i : Fin 4) : vol (doubleAt x i) = 2 * vol x := by
  fin_cases i <;> simp +decide [vol,doubleAt,Fin.prod_univ_four,Function.update_apply] <;> ring

private theorem stop {b : ℕ} {x : Box} {i : Fin 4} (h : b ≤ x i) :
    clip b (doubleAt x i) = clip b x := by
  funext j
  by_cases he : j = i
  · subst j
    simp [clip,doubleAt,min_eq_right h,min_eq_right (by omega : b ≤ 2*x i)]
  simp [clip,doubleAt,he]

private theorem cross {b : ℕ} {x : Box} {i : Fin 4} (h : 2*x i ≤ b) :
    clip b (doubleAt x i) = doubleAt (clip b x) i := by
  funext j
  by_cases he : j = i
  · subst j
    simp [clip,doubleAt,min_eq_left h,min_eq_left (by omega : x i ≤ b)]
  simp [clip,doubleAt,he]

private theorem clipped {b : ℕ} {x : Box} {i : Fin 4} (h : x i ≤ b) :
    clip b (doubleAt x i) ≤ doubleAt (clip b x) i := by
  intro j
  by_cases he : j = i
  · subst j
    simp [clip,doubleAt,min_eq_left h]
  simp [clip,doubleAt,he]

private theorem twice {b : ℕ} {x : Box} (h : x ≤ cube b) (i : Fin 4) :
    doubleAt x i ≤ cube (2*b) := by
  intro j
  have hi : x i ≤ b := h i
  have hj : x j ≤ b := h j
  simp only [doubleAt,cube,Function.update_apply]
  split <;> omega

structure Local (p : Box → ℝ) (b : ℕ) : Prop where
  mono : ∀ {x y : Box}, cube 2 ≤ x → x ≤ y → y ≤ cube (2*b) → p y ≤ p x
  square : ∀ {x : Box} (i : Fin 4), cube 2 ≤ x → x ≤ cube b → dropAt p x i ≤ 1/10 →
    dropAt p (doubleAt x i) i ≤ 2 * (dropAt p x i)^2

private theorem stretch {A B x y : ℝ} (ha : 0 < A) (hab : A ≤ B)
    (h : 2*A*y ≤ 2*(A*x)^2) : 2*B*y ≤ 2*(B*x)^2 := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_left h (ha.le.trans hab),
    mul_nonneg (sub_nonneg.mpr hab)
      (show 0 ≤ A*B*x^2 from mul_nonneg (mul_nonneg ha.le (ha.le.trans hab)) (sq_nonneg _))]

theorem law {p : Box → ℝ} {b : ℕ} (hb : 2 ≤ b) (hl : Local p b) :
    Law (p ∘ clip b) where
  mono := by
    intro x y hx h
    exact hl.mono (clip_min hb hx) (clip_mono b h)
      ((clip_le b y).trans (fun _ => show b ≤ 2*b by omega))
  square := by
    intro x i hx hs
    by_cases h : 2*x i ≤ b
    · let u := clip b x
      have hu : cube 2 ≤ u := clip_min hb hx
      have hb' : u ≤ cube b := clip_le b x
      have he := cross h
      have hvol : vol u ≤ vol x := vol_mono (fun _ => min_le_left _ _)
      have hd : p (doubleAt u i) ≤ p u := hl.mono hu (grow u i) (twice hb' i)
      have h₁ : dropAt p u i ≤ 1/10 := by
        simp only [dropAt,Function.comp_apply,he] at hs
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hvol (by norm_num : (0:ℝ) ≤ 2)) (sub_nonneg.mpr hd)).trans hs
      have hm := hl.square i hu hb' h₁
      have htop : p (doubleAt (doubleAt u i) i) ≤ p (clip b (doubleAt (doubleAt x i) i)) := by
        have h' : doubleAt x i i ≤ b := by simpa [doubleAt] using h
        have he' : doubleAt u i ≤ cube b := he ▸ clip_le b (doubleAt x i)
        have hv := clipped h'
        rw [he] at hv
        exact hl.mono (clip_min hb ((hx.trans (grow _ i)).trans (grow _ i))) hv (twice he' i)
      simp only [dropAt,vol_double] at hm
      simp only [dropAt,Function.comp_apply,he,vol_double]
      have hs' := stretch (mul_pos (by norm_num : (0:ℝ) < 2) (vol_pos hu))
        (mul_le_mul_of_nonneg_left hvol (by norm_num)) (y := p (doubleAt u i) -
          p (doubleAt (doubleAt u i) i)) (x := p u - p (doubleAt u i)) hm
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_left htop _)
        (show 0 ≤ 2*(2*vol x) by have := vol_pos hx; positivity)).trans hs'
    · have h' : b ≤ doubleAt x i i := by simp [doubleAt]; omega
      simp only [dropAt,Function.comp_apply,stop h',sub_self,mul_zero]
      positivity

end Cluster
