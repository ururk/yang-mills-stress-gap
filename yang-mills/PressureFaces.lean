import PressureLaw

/-! Converting one-axis logarithmic trace inequalities into a
four-dimensional pressure law. -/
noncomputable section
namespace Pressure

def normalized (f : Box → ℝ) (x : Box) : ℝ := f x / vol x

def Along (x y : Box) (i : Fin 4) : Prop := ∀ j, j ≠ i → x j = y j

variable {f : Box → ℝ} {x y : Box} {i : Fin 4}

lemma vol_pos (hx : cube 2 ≤ x) : 0 < vol x := by
  refine Finset.prod_pos fun j _ => Nat.cast_pos.mpr ?_
  exact (by decide : 0 < 2).trans_le (hx j)

lemma grow (x : Box) (i : Fin 4) : x ≤ doubleAt x i := by
  intro j
  simp only [doubleAt,Function.update_apply]
  split
  · next h => subst j; omega
  exact le_rfl

lemma along_double (x : Box) (i : Fin 4) : Along x (doubleAt x i) i := by
  intro j h
  simp [doubleAt,h]

private lemma vol_eq (h : Along x y i) :
    (y i : ℝ) * vol x = (x i : ℝ) * vol y := by
  unfold vol
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => (y j : ℝ)) (Finset.mem_univ i),
    mul_left_comm]
  congr 2
  exact Finset.prod_congr rfl fun j hj => congrArg Nat.cast (h j (Finset.mem_erase.mp hj).1)

lemma normalized_drop (f : Box → ℝ) (hx : cube 2 ≤ x) (i : Fin 4) :
    dropAt (normalized f) x i = 2 * f x - f (doubleAt x i) := by
  have hi : 0 < (x i : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (hx i))
  have hd : vol (doubleAt x i) = 2 * vol x := by
    have h := vol_eq (along_double x i)
    rw [show doubleAt x i i = 2 * x i by simp [doubleAt], Nat.cast_mul,Nat.cast_ofNat] at h
    apply mul_left_cancel₀ hi.ne'
    rw [← h]
    ring
  have h := vol_pos hx
  unfold dropAt normalized
  rw [hd]
  field_simp

private lemma along_mono (hx : cube 2 ≤ x) (hy : cube 2 ≤ y) (h : Along x y i)
    (hf : f y * x i ≤ f x * y i) : normalized f y ≤ normalized f x := by
  have hi : 0 < (x i : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (hx i))
  rw [normalized,normalized,div_le_div_iff₀ (vol_pos hy) (vol_pos hx)]
  apply le_of_mul_le_mul_right _ hi
  calc
    _ = f y * x i * vol x := by ring
    _ ≤ f x * y i * vol x := mul_le_mul_of_nonneg_right hf (vol_pos hx).le
    _ = _ := by rw [mul_assoc,vol_eq h]; ring

theorem of_axes (f : Box → ℝ)
    (hm : ∀ {x y : Box} (i : Fin 4), cube 2 ≤ x → x ≤ y → Along x y i →
      f y * x i ≤ f x * y i)
    (hs : ∀ {x : Box} (i : Fin 4), cube 2 ≤ x → 2*f x - f (doubleAt x i) ≤ 1/10 →
      2*f (doubleAt x i) - f (doubleAt (doubleAt x i) i) ≤
        2 * (2*f x - f (doubleAt x i))^2) :
    Law (normalized f) where
  square := by
    intro x i hx
    rw [normalized_drop f hx,normalized_drop f (hx.trans (grow x i))]
    exact hs i hx
  mono := by
    intro x y hx h
    let mix (s : Finset (Fin 4)) : Box := fun i => if i ∈ s then y i else x i
    have lower (s) : cube 2 ≤ mix s := by
      intro i
      unfold mix
      split
      · exact (hx.trans h) i
      exact hx i
    have claim (s) : normalized f (mix s) ≤ normalized f x := by
      induction s using Finset.induction_on with
      | empty => simp [mix]
      | @insert i s hi ih =>
        have he : Along (mix s) (mix (insert i s)) i := by
          intro j hj
          simp [mix,hj]
        have hv : mix s ≤ mix (insert i s) := by
          intro j
          by_cases hj : j = i
          · simpa [mix,hj,hi] using h i
          exact (he j hj).le
        exact (along_mono (lower s) (lower _) he (hm i (lower s) hv he)).trans ih
    simpa [mix] using claim Finset.univ

lemma cube_delta (f : Box → ℝ) {t : ℕ} (ht : 2 ≤ t) :
    delta (normalized f) t = 16 * f (cube t) - f (cube (2*t)) := by
  have h : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv (m : ℕ) : vol (cube m) = (m:ℝ)^4 := by simp [vol,cube]
  simp only [delta,normalized,hv,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

end Pressure
