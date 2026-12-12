import PressureLaw

/-!
A small pressure drop on one four-cube improves quadratically on the
doubled cube. We double the axes in order, keeping a common normalization
for the four intermediate differences.
-/
noncomputable section
namespace Pressure

private def row (t j : ℕ) : Box :=
  fun i => if i.val < j then 2*(2*t) else 2*t

private def cumulative (p : Box → ℝ) (t : ℕ) (x : Box) : ℝ :=
  16 * (t : ℝ)^4 * (p (cube t) - p x)

private def tracked (p : Box → ℝ) (t j : ℕ) (k : ℝ) : Prop :=
  vol (row t j) = k * (16 * (t : ℝ)^4) ∧
  cumulative p t (row t j) ≤ delta p t + 2*(k-1)*(delta p t)^2

private theorem twice_vol (x : Box) (i : Fin 4) : vol (doubleAt x i) = 2 * vol x := by
  fin_cases i <;> simp +decide [vol, doubleAt, Fin.prod_univ_four, Function.update_apply] <;> ring

private theorem cross {p : Box → ℝ} (hp : Law p) {t : ℕ} (ht : 2 ≤ t)
    (hs : delta p t ≤ 1/1000) (i : Fin 4) {k : ℝ} (hk : 0 < k) (hu : k ≤ 8)
    (prev : tracked p t i.val k) : tracked p t (i.val+1) (2*k) := by
  let X := row t i.val
  let A := Function.update X i t
  have hnext : row t (i.val+1) = doubleAt X i := by
    funext b
    by_cases h : b = i
    · subst b
      simp [X, row, doubleAt]
    · have hne : b.val ≠ i.val := mt Fin.ext h
      simp only [doubleAt, Function.update_of_ne h, X, row]
      split_ifs <;> omega
  have hA : cube t ≤ A := by
    intro b
    simp only [cube, A, X, row, Function.update_apply]
    split_ifs <;> omega
  have htA : cube 2 ≤ A := le_trans (show cube 2 ≤ cube t from fun _ => ht) hA
  have hAX : A ≤ X := by
    intro b
    simp only [A, X, row, Function.update_apply]
    split_ifs <;> omega
  have hback : doubleAt A i = X := by
    funext b
    by_cases h : b = i
    · subst b
      simp [doubleAt, A, X, row]
    · simp [doubleAt, A, h]
  obtain ⟨hv,hc⟩ := prev
  change vol X = _ at hv
  change cumulative p t X ≤ _ at hc
  unfold tracked
  rw [hnext, twice_vol, hv, mul_assoc]
  refine ⟨rfl,?_⟩
  have ha : 2 * vol A = k * (16 * (t : ℝ)^4) := by
    rw [← twice_vol A i, hback, hv]
  have hd : 0 ≤ dropAt p A i := by
    rw [dropAt, hback, ha]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hp.mono htA hAX))
  have hd' : dropAt p A i ≤ k * cumulative p t X := by
    rw [dropAt, hback, ha, cumulative, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (hp.mono (fun _ => ht) hA) _)
        (by positivity)) hk.le
  have hδ : 0 ≤ delta p t := by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (hp.mono (x := cube t) (y := cube (2*t)) (fun _ => ht)
      (fun _ => show t ≤ 2*t by omega))
  have hb : cumulative p t X ≤ 6/5 * delta p t := by
    nlinarith only [hc, mul_le_mul_of_nonneg_left hs hδ, hδ,
      mul_le_mul_of_nonneg_right hu (sq_nonneg (delta p t))]
  have bound := hd'.trans (mul_le_mul_of_nonneg_left hb hk.le)
  have small : dropAt p A i ≤ 1/10 := by
    linarith only [bound, mul_le_mul_of_nonneg_right hu hδ, hs]
  have sq := hp.square i htA small
  rw [hback] at sq
  have he : dropAt p X i ≤ 4*k^2*(delta p t)^2 := by
    nlinarith only [sq, pow_le_pow_left₀ hd bound 2, sq_nonneg (k * delta p t)]
  have heq : dropAt p X i =
      2*k*(cumulative p t (doubleAt X i) - cumulative p t X) := by
    rw [dropAt, hv]
    unfold cumulative
    ring
  rw [heq] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*k)
  linarith only [he, mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*k by positivity)]

theorem double {p : Box → ℝ} (hp : Law p) {t : ℕ} (ht : 2 ≤ t)
    (hs : delta p t ≤ 1/1000) : delta p (2*t) ≤ 480 * (delta p t)^2 := by
  have h0 : tracked p t 0 1 := by
    have e : row t 0 = cube (2*t) := by ext i; simp [row, cube]
    rw [tracked,e]
    refine ⟨?_,?_⟩
    · simp [vol,cube]
      ring
    · simp [cumulative,delta]
  have h1 := cross hp ht hs 0 (k := 1) (by norm_num) (by norm_num) h0
  have h2 := cross hp ht hs 1 (k := 2*1) (by norm_num) (by norm_num) h1
  have h3 := cross hp ht hs 2 (k := 2*(2*1)) (by norm_num) (by norm_num) h2
  have h4 := cross hp ht hs 3 (k := 2*(2*(2*1))) (by norm_num) (by norm_num) h3
  have e : row t 4 = cube (2*(2*t)) := by
    funext i
    exact if_pos i.isLt
  have hf : cumulative p t (row t 4) ≤
      delta p t + 2*(2*(2*(2*(2*1)))-1)*(delta p t)^2 := h4.2
  rw [e] at hf
  unfold delta cumulative at hf
  unfold delta
  push_cast
  linarith only [hf]

end Pressure
