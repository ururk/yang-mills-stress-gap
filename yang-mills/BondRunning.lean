import BondObstruction

/-! A bounded number of nonnegative exchange-invariant terms has limiting
best relative L¹ error one. The zero approximation has error one. -/
noncomputable section
namespace Bond
open Slice MeasureTheory Filter YangMills YangMills.Wilson
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]

theorem empty_error (β : ℝ) (l : Rect.Size) :
    error μ β (fun _ : Twins g l => 0) = 1 := by
  have hn (z : Twins g l) : 0 ≤ density β z :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  simp only [error, sub_zero, abs_of_nonneg (hn _)]
  rw [density_integral,div_self (sq_pos_of_pos (Rect.positive μ β _)).ne']

private theorem budget {m M : ℕ} {ε k d a : ℝ} (he : 0 < ε) (hk : 0 < k)
    (hm : m ≤ M) (hd : d < ε / (2*((M:ℝ)+1)) / k)
    (ha : a < ε / (2*((M:ℝ)+1))) : (m:ℝ) * (k*d+a) ≤ ε := by
  have hi := (lt_div_iff₀ hk).mp hd
  have h₁ : k*d+a ≤ ε / ((M:ℝ)+1) := by
    rw [div_mul_eq_div_div] at hi ha
    have h₂ : k*d+a ≤ 2 * (ε / 2 / ((M:ℝ)+1)) := by linarith only [hi,ha]
    convert h₂ using 1
    ring
  have h₂ : (m:ℝ) ≤ (M:ℝ)+1 := (Nat.cast_le.mpr hm).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity)))

theorem bounded [μ.IsHaarMeasure] (hg : g.IsSimple) (M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ (h : ℕ+) (i : Fin 4)
      {I : Type} [Fintype I] {u : I → Twins g (shape h i) → ℝ},
      Fintype.card I ≤ M → (∀ j, Piecewise h (u j)) → (∀ j z, 0 ≤ u j z) →
      1 - ε ≤ error μ β (fun z => ∑ j, u j z) := by
  let b := ε / (2*((M:ℝ)+1))
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨k,hk,hv⟩ := small_haar μ hg hb
  filter_upwards [Orbit.small_density μ (div_pos hb hk)] with β hβ h i I _ u hm hu hn
  refine le_trans (sub_le_sub_left (budget he hk hm (hβ (shape h i)) hv) _)
    (lower μ β h i hu hn hk.le (fun t => Real.exp (-k*t)) ?_ ?_ ?_)
  · fun_prop
  · intro t ht
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) ht)⟩
  · intro t _
    linarith only [Real.add_one_le_exp (-k*t)]

theorem running {B : Maxwell.Reference g} {C : WilsonFamily g}
    (hg : g.IsSimple) (W : WilsonData B C) (M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p (h : ℕ+) (i : Fin 4)
      {I : Type} [Fintype I] {u : I → Twins g (shape h i) → ℝ},
      Fintype.card I ≤ M → (∀ j, Piecewise h (u j)) → (∀ j z, 0 ≤ u j z) →
      1 - ε ≤ error C.haar (C.beta N p) (fun z => ∑ j, u j z) := by
  let _ := C.probability
  let _ := C.invariantHaar
  obtain ⟨b,hb⟩ := eventually_atTop.1 (bounded C.haar hg M he)
  filter_upwards [Orbit.late_beta W b] with N hN p
  exact hb _ (hN p)

end Bond
