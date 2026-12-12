import PressureSeed

/-! A comparison may include a constant and an extensive term. Neither
enters the second difference. Errors need only vanish at fixed box size. -/
noncomputable section
namespace Pressure
open Real MeasureTheory YangMills

def Fits (f u : Box → ℝ) (H : ℕ) (ε : ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x : Box, cube 2 ≤ x → x ≤ cube (H*3) →
    |f x - u x - (a * vol x + b)| ≤ ε

theorem fits_self (f : Box → ℝ) (H : ℕ) {ε : ℝ} (he : 0 < ε) : Fits f f H ε := by
  exact ⟨0,0,fun _ _ _ => by simpa using he.le⟩

theorem comparison {f u : Box → ℝ} {H : ℕ} {ε : ℝ} (hH : 2 ≤ H) (h : Fits f u H ε) :
    residual f H ≤ residual u H + 4*ε := by
  obtain ⟨a,b,h⟩ := h
  have hh : cube 2 ≤ cube H := fun _ => hH
  have top {k : ℕ} (hk : k ≤ 3) : frame H k ≤ cube (H*3) := by
    intro i
    simp only [frame,cube,Function.update_apply]
    split
    · exact Nat.mul_le_mul_left _ hk
    omega
  have h₁ := (abs_le.mp (h _ hh (fun _ => show H ≤ H*3 by omega))).2
  have h₂ := (abs_le.mp (h _ (hh.trans (frame_start (by decide : 1 ≤ 2) H))
    (top (by decide)))).1
  have h₃ := (abs_le.mp (h _ (hh.trans (frame_start (by decide : 1 ≤ 3) H))
    (top (by decide)))).2
  rw [frame_vol] at h₂ h₃
  push_cast at h₂ h₃
  unfold residual
  linarith

lemma exp_bound {E x : ℝ} (he : 0 < E) (hu : E ≤ 1) (hx : 2*x < E) :
    exp x - 1 < E := by
  have h : 0 < 1 - x := by linarith
  have h1 := Real.add_one_le_exp (-x)
  rw [Real.exp_neg,inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h1
  rw [sub_lt_iff_lt_add]
  apply lt_of_mul_lt_mul_left _ h.le
  nlinarith [mul_lt_mul_of_pos_right hx he]

theorem compare_seed {g : GaugeGroup} (μ : Measure g.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (β : ℝ) (d : ℕ+)
    {s H : ℕ} (hs : 2 ≤ s) (hH : s ≤ H) (hu : test (Rect.logZ μ β d) s ≤ 1/1000)
    {f : Box → ℝ} (h : Fits f (Rect.logZ μ β d) H (exp (-rate s * (2 * H)) / 16)) :
    exp (residual f H) - 1 < exp (-rate s * (2 * H)) := by
  apply exp_bound (exp_pos _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rate_pos hs).le) (by positivity)))
  linarith [comparison (hs.trans hH) h, finite_seed μ β d hs hH hu]

end Pressure
