import OrbitWindow

/-! Five dyadic enlargements turn a passing pressure box into a
passing test of the bounded observable, at the same coupling. -/
noncomputable section
namespace Orbit
open YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] (β : ℝ)

private theorem sharpen {t : ℕ} {a b : ℝ} (ht : 2 ≤ t) (ha : a ≤ 1/1000)
    (hab : 480*a^2 ≤ b) (hs : Physical.drop μ β t ≤ a) :
    Physical.drop μ β (2*t) ≤ b := by
  have hn : 0 ≤ Physical.drop μ β t := by
    have hv := Pressure.delta_pos (Rect.pressure_law μ β 1) ht
    rw [Pressure.cube_delta _ ht] at hv
    exact hv
  exact (Pressure.measured_double μ β 1 ht (hs.trans ha)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hs 2) (by norm_num)).trans hab)

theorem five {t : ℕ} (ht : 2 ≤ t) (hs : Physical.drop μ β t ≤ 1/1000) :
    Physical.drop μ β (32*t) ≤ 1/100000000000 := by
  have h1 : Physical.drop μ β (2*t) ≤ 1/2000 :=
    sharpen μ β ht le_rfl (by norm_num) hs
  have h2 : Physical.drop μ β (2*(2*t)) ≤ 1/8000 :=
    sharpen μ β (by omega) (by norm_num) (by norm_num) h1
  have h3 : Physical.drop μ β (2*(2*(2*t))) ≤ 1/100000 :=
    sharpen μ β (by omega) (by norm_num) (by norm_num) h2
  have h4 : Physical.drop μ β (2*(2*(2*(2*t)))) ≤ 1/20000000 :=
    sharpen μ β (by omega) (by norm_num) (by norm_num) h3
  rw [show 32*t = 2*(2*(2*(2*(2*t)))) by omega]
  exact sharpen μ β (by omega) (by norm_num) (by norm_num) h4

private theorem from_square {x : ℝ} (hx : x^2 ≤ 2*(1/100000000000)) : x ≤ 1/120002 := by
  by_contra! he
  exact (lt_of_le_of_lt (by norm_num : (2:ℝ)*(1/100000000000) ≤ (1/120002)^2)
    (pow_lt_pow_left₀ he (by norm_num) (by decide : (2:ℕ) ≠ 0))).not_ge hx

theorem full_to_low {t : ℕ} (hb : 0 < β) (ht : 2 ≤ t) (hs : Physical.drop μ β t ≤ 1/1000)
    (h : ℕ+) (hh : 2*h.val = 32*t) (i : Fin 4) : low μ β h i ≤ 1/120002 := by
  have h1 := low_pressure μ β h i hb
  rw [hh] at h1
  exact from_square (h1.trans (mul_le_mul_of_nonneg_left (five μ β ht hs) (by norm_num)))

variable {B : Maxwell.Reference g} {C : WilsonFamily g}

def LowWindow (C : WilsonFamily g) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop, LowAt C K N p

theorem low_iff (W : WilsonData B C) : LowWindow C ↔ Window C := by
  let _ := C.probability
  let _ := C.invariantHaar
  rw [window_iff W]
  constructor
  · rintro ⟨K,hK,h⟩
    exact ⟨K,hK,h.mono fun p hp =>
      (hp.and_eventually (low_to_full W K)).mono fun _ hn => hn.2 p hn.1⟩
  · rintro ⟨K,hK,h⟩
    refine ⟨32*K,by positivity,h.mono fun p hp => (hp.and_eventually (late_beta W 1)).mono ?_⟩
    rintro N ⟨⟨t,ht,hu,hs⟩,hf⟩
    let d : ℕ+ := ⟨16*t,by omega⟩
    have hd : 2*d.val = 32*t := by change 2*(16*t) = 32*t; omega
    refine ⟨d,?_,full_to_low _ _ (zero_lt_one.trans_le (hf p)) ht hs d hd⟩
    rw [hd,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)

end Orbit
