import BalanceDecay
import OrbitTarget

/-! At a bounded physical length, a single small total excess is
equivalent to uniformly small excess above some physical length.
The bare coupling is held fixed as the test size varies. -/
noncomputable section
namespace Balance
open YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) (β : ℝ)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem test {t : ℕ} (ht : 2 ≤ t) (hs : total μ β t ≤ 1/16000) :
    Physical.drop μ β t ≤ 1/1000 := by
  unfold total at hs
  linarith only [lower μ β ht,hs]

theorem bounded {d : ℕ+} {K : ℝ} (hk : 0 < K) (hp : Physical.PassAt μ β d K)
    {H t : ℕ} (hh : K ≤ (H:ℝ)) (ht : H*d.val ≤ t) :
    total μ β t ≤ Real.exp (-Physical.speed K * (2*H)) := by
  obtain ⟨s,hs,hu,hv⟩ := hp
  have hu' : (s:ℝ) ≤ (H:ℝ) * d.val :=
    hu.trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  have hx : s ≤ H*d.val := by exact_mod_cast hu'
  apply (decay μ β hs (hx.trans ht) hv).trans
  apply Real.exp_le_exp.mpr
  have hsp : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : Physical.speed K ≤ Pressure.rate s * d.val := by
    unfold Physical.speed Pressure.rate
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]
  have hy : (H:ℝ) * d.val ≤ (t:ℝ) := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_left hy (Pressure.rate_pos hs).le,
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg H)]

variable {C : WilsonFamily g}

def Fixed (C : WilsonFamily g) : Prop :=
  ∃ H : ℕ, 2 ≤ H ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    total C.haar (C.beta N p) (H * (C.denominator N).val) ≤ 1/16000

def SmallTail (C : WilsonFamily g) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 2 ≤ H ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    ∀ t : ℕ, H * (C.denominator N).val ≤ t → total C.haar (C.beta N p) t < ε

theorem fixed_pass (hc : Fixed C) :
    ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      Physical.PassAt C.haar (C.beta N p) (C.denominator N) K := by
  let _ := C.probability
  let _ := C.invariantHaar
  obtain ⟨H,hh,he⟩ := hc
  refine ⟨H,Nat.cast_pos.mpr (by omega),he.mono fun p hp => hp.mono ?_⟩
  intro N hN
  have hx := hh.trans (Nat.le_mul_of_pos_right _ (C.denominator N).property)
  exact ⟨_,hx,(Nat.cast_mul _ _).le,test _ _ hx hN⟩

theorem small_tail {K : ℝ} (hk : 0 < K)
    (he : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      Physical.PassAt C.haar (C.beta N p) (C.denominator N) K) : SmallTail C := by
  let _ := C.probability
  let _ := C.invariantHaar
  intro ε hε
  have ha := Physical.speed_pos hk
  obtain ⟨H,hH⟩ := exists_nat_gt (max 2 (max K (-Real.log ε / (2*Physical.speed K))))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hH
  obtain ⟨hK,h₃⟩ := max_lt_iff.mp h₂
  have hx : Real.exp (-Physical.speed K * (2*H)) < ε := by
    rw [← Real.lt_log_iff_exp_lt hε]
    linarith only [(div_lt_iff₀ (by positivity)).mp h₃]
  refine ⟨H,by exact_mod_cast h₁.le,he.mono fun p hp => hp.mono ?_⟩
  intro N hN t ht
  exact (bounded _ _ hk hN hK.le ht).trans_lt hx

theorem fixed_iff : Fixed C ↔ SmallTail C := by
  constructor
  · intro h
    obtain ⟨_,hk,he⟩ := fixed_pass h
    exact small_tail hk he
  · intro h
    obtain ⟨H,hh,he⟩ := h (1/16000) (by norm_num)
    exact ⟨H,hh,he.mono fun _ hp => hp.mono fun _ hn => (hn _ le_rfl).le⟩

theorem window_iff {B : Maxwell.Reference g} (W : WilsonData B C) : Fixed C ↔ Orbit.Window C := by
  rw [Orbit.window_iff W]
  constructor
  · exact fixed_pass
  · rintro ⟨_,hk,he⟩
    exact fixed_iff.mpr (small_tail hk he)

end Balance
