import PressureLaw

/-! Iteration from one scale, followed by interpolation. The large box
need not have side divisible by the initial test length. -/
noncomputable section
namespace Pressure
open Real

variable {p : Box → ℝ}

lemma delta_pos (hp : Law p) {t : ℕ} (ht : 2 ≤ t) : 0 ≤ delta p t := by
  have hh := hp.mono (x := cube t) (y := cube (2*t)) (fun _ => ht)
    (fun _ => show t ≤ 2*t by omega)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hh)

def Step (p : Box → ℝ) : Prop :=
  ∀ {t : ℕ}, 2 ≤ t → delta p t ≤ 1/1000 → delta p (2*t) ≤ 480 * (delta p t)^2

private lemma small (hp : Law p) (step : Step p) {t : ℕ}
    (ht : 2 ≤ t) (hs : delta p t ≤ 1/1000) :
    delta p (2*t) ≤ delta p t := by
  have h := delta_pos hp ht
  exact (step ht hs).trans (by nlinarith)

private lemma reach (hp : Law p) (step : Step p) {H s : ℕ} {a : ℝ}
    (hs : 2 ≤ s) (hH : s ≤ H) (hu : delta p s ≤ 1/1000)
    (hv : 500 * delta p s ≤ exp (-a*s)) :
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ H ∧ H < 2*t ∧ delta p t ≤ 1/1000 ∧
      500 * delta p t ≤ exp (-a*t) := by
  by_cases hh : H < 2*s
  · exact ⟨s,hs,hH,hh,hu,hv⟩
  have hv' : 500 * delta p (2*s) ≤ exp (-a*((2*s:ℕ):ℝ)) := by
    push_cast
    rw [show -a*(2*s : ℝ) = -a*s + -a*s by ring, Real.exp_add]
    have hd := delta_pos hp hs
    have hsq := mul_self_le_mul_self (by positivity) hv
    nlinarith [step hs hu, sq_nonneg (delta p s)]
  exact reach hp step (s := 2*s) (by omega) (by omega) ((small hp step hs hu).trans hu) hv'
termination_by H-s
decreasing_by omega

private lemma envelope (hp : Law p) (step : Step p) {H t : ℕ}
    (ht : 2 ≤ t) (htH : t ≤ H) (hH : H < 2*t) (hs : delta p t ≤ 1/1000)
    (i : Fin 4) : dropAt p (cube H) i ≤ 3 * delta p t := by
  have h1 := hp.mono (x := cube t) (y := cube H) (fun _ => ht) (fun _ => htH)
  have h2 : p (cube (2*(2*t))) ≤ p (doubleAt (cube H) i) := by
    apply hp.mono <;> intro j <;> simp only [doubleAt,cube,Function.update_apply] <;>
      split <;> omega
  have h3 : 0 ≤ p (cube t) - p (cube (2*(2*t))) :=
    sub_nonneg.mpr (hp.mono (fun _ => ht) (fun _ => show t ≤ 2*(2*t) by omega))
  have hv : vol (cube H) = (H:ℝ)^4 := by simp [vol,cube]
  have h4 : (H:ℝ)^4 ≤ (2*(t : ℝ))^4 := by
    gcongr
    exact_mod_cast hH.le
  have hb := small hp step ht hs
  have hn := delta_pos hp ht
  unfold dropAt
  rw [hv]
  calc
    _ ≤ 2 * (2*(t:ℝ))^4 * (p (cube t) - p (cube (2*(2*t)))) := by
      exact (mul_le_mul_of_nonneg_left (sub_le_sub h1 h2) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by gcongr) h3)
    _ ≤ _ := by
      unfold delta at hb hn ⊢
      push_cast at hb
      linarith

lemma seed_bound (hp : Law p) (step : Step p) {H s : ℕ} (hs : 2 ≤ s)
    (hH : s ≤ H) (hu : delta p s ≤ 1/1000) (i : Fin 4) :
    2 * dropAt p (cube H) i < exp (-(log 2 / (4 * s)) * (2 * H)) ∧
    dropAt p (cube H) i ≤ 1/2 := by
  have hsp : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  let a : ℝ := log 2 / s
  have ha : 0 < a := div_pos (log_pos (by norm_num)) hsp
  have hv : 500 * delta p s ≤ exp (-a*s) := by
    rw [neg_mul,show a*s = log 2 by exact div_mul_cancel₀ _ hsp.ne',
      Real.exp_neg,Real.exp_log (by norm_num)]
    linarith
  obtain ⟨t,ht,htH,hh,hu',hv'⟩ := reach hp step hs hH hu hv
  have he := envelope hp step ht htH hh hu' i
  refine ⟨?_,by linarith⟩
  have hE : exp (-a*t) < exp (-(log 2 / (4 * s)) * (2 * H)) := by
    rw [Real.exp_lt_exp, show -(log 2 / (4 * s)) * (2 * H) = -a/2*H by unfold a; ring]
    have hh' : (H:ℝ) < 2*(t:ℝ) := by exact_mod_cast hh
    nlinarith
  linarith [delta_pos hp ht]

end Pressure
