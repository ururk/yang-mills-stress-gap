import FrostPressure
import BalanceTarget

/-! A pressure test on restricted integrals. If the log error on each
cube is at most 2/t then a test at fixed physical length is equivalent
to the unrestricted bounded-length criterion. -/
noncomputable section
namespace Frost
open MeasureTheory Filter Pressure YangMills YangMills.Wilson
open scoped WilsonCut

variable {g : GaugeGroup}

theorem log_loss {Z R f : ℝ} (hz : 0 < Z) (hf : 2 ≤ f)
    (h : 0 ≤ Z - R ∧ Z - R ≤ (1/f)*Z) :
    0 < R ∧ 0 ≤ Real.log Z - Real.log R ∧ Real.log Z - Real.log R ≤ 2/f := by
  have hp : 0 < f := by linarith only [hf]
  have hl : Z ≤ 2*R := by
    have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hf
    linarith only [h.2,mul_le_mul_of_nonneg_right hu hz.le]
  have hr : 0 < R := by linarith only [hz,hl]
  refine ⟨hr,sub_nonneg.mpr (Real.log_le_log hr (sub_nonneg.mp h.1)),?_⟩
  rw [← Real.log_div hz.ne' hr.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hz hr)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hr]
  have he := mul_le_mul_of_nonneg_left hl (one_div_pos.mpr hp).le
  have hu := h.2
  simp only [div_eq_mul_inv] at he hu ⊢
  linarith only [hu,he]

def Close (μ : Measure g.image) (R : ℝ → ℕ → ℝ) : Prop :=
  ∀ β ≥ 1, ∀ t : ℕ, 2 ≤ t → Real.log β ≤ (t:ℝ) →
    0 ≤ Rect.logZ μ β 1 (cube t) - R β t ∧
    Rect.logZ μ β 1 (cube t) - R β t ≤ 2/(t:ℝ)

def change (R : ℝ → ℕ → ℝ) (β : ℝ) (t : ℕ) :=
  16*R β t - R β (2*t)

theorem close_drop {μ : Measure g.image} {R : ℝ → ℕ → ℝ} (hc : Close μ R)
    {β : ℝ} (hb : 1 ≤ β) {t : ℕ} (ht : 2 ≤ t) (hl : Real.log β ≤ (t:ℝ)) :
    |Physical.drop μ β t - change R β t| ≤ 32/(t:ℝ) := by
  obtain ⟨h₁,h₂⟩ := hc β hb t ht hl
  have hd : (t:ℝ) ≤ ((2*t:ℕ):ℝ) := by exact_mod_cast (by omega : t ≤ 2*t)
  obtain ⟨h₃,h₄⟩ := hc β hb (2*t) (by omega) (hl.trans hd)
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hp hd
  unfold Physical.drop Pressure.test change
  rw [abs_le]
  simp only [div_eq_mul_inv] at h₂ h₃ h₄ he ⊢
  constructor
  · linarith only [h₁,h₄,he,inv_pos.mpr hp]
  · linarith only [h₂,h₃]

variable {B : Maxwell.Reference g} {C : WilsonFamily g} {R : ℝ → ℕ → ℝ}

def AtScale (C : WilsonFamily g) (R : ℝ → ℕ → ℝ) : Prop :=
  ∃ H : ℕ, 2 ≤ H ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    change R (C.beta N p) (H * (C.denominator N).val) ≤ 1/2000

theorem close_running (W : WilsonData B C) (hc : Close C.haar R) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p t : ℕ, (C.denominator N).val ≤ t →
      |Physical.drop C.haar (C.beta N p) t - change R (C.beta N p) t| < ε := by
  have hd : Tendsto (fun N => ((C.denominator N).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  filter_upwards [Orbit.late_beta W 1,Balance.area_running W 0 1 zero_lt_one,
    hd.eventually (eventually_gt_atTop (32/ε)),
    C.denominatorStrict.tendsto_atTop.eventually (eventually_ge_atTop 2)] with N hb hl hs ht p t hd'
  have hv : 0 < ((C.denominator N).val:ℝ) := Nat.cast_pos.mpr (C.denominator N).property
  have hle : ((C.denominator N).val:ℝ) ≤ (t:ℝ) := Nat.cast_le.mpr hd'
  have hj := (div_lt_iff₀ hv).mp (hl p)
  have hk : Real.log (C.beta N p) ≤ (t:ℝ) :=
    by linarith only [hj,hle,Real.log_nonneg (hb p)]
  refine (close_drop hc (hb p) (ht.trans hd') hk).trans_lt ?_
  rw [div_lt_iff₀ (hv.trans_le hle),mul_comm]
  exact (div_lt_iff₀ he).mp (hs.trans_le hle)

private theorem upper_test {a b : ℝ} (hb : b ≤ 1/2000) (h : |a-b| < 1/5000) :
    a ≤ 1/1000 := by linarith only [hb,(abs_lt.mp h).2]

private theorem lower_test {a b c d : ℝ} (hc : c * d < 1/100000) (h : |a-b| < 1/5000)
    (ha : a ≤ 16 * c * d) : b ≤ 1/2000 := by linarith only [hc,(abs_lt.mp h).1,ha]

theorem stable (W : WilsonData B C) (hc : Close C.haar R) :
    AtScale C R ↔ Balance.Fixed C := by
  let _ := C.probability
  let _ := C.invariantHaar
  have hu := close_running W hc (show (0:ℝ) < 1/5000 by norm_num)
  constructor
  · rintro ⟨H,hH,h⟩
    rw [Balance.window_iff W,Orbit.window_iff W]
    refine ⟨H,Nat.cast_pos.mpr (by omega),h.mono fun p hp => (hp.and_eventually hu).mono ?_⟩
    rintro N ⟨h₁,h₂⟩
    have ht := hH.trans (Nat.le_mul_of_pos_right _ (C.denominator N).property)
    refine ⟨_,ht,(Nat.cast_mul _ _).le,?_⟩
    have hv := h₂ p (H*(C.denominator N).val) (Nat.le_mul_of_pos_left _ (by omega))
    exact upper_test h₁ hv
  · intro hh
    obtain ⟨H,hH,h⟩ := Balance.fixed_iff.mp hh _ (show (0:ℝ) < 1/100000 by norm_num)
    refine ⟨H,hH,h.mono fun p hp => (hp.and_eventually hu).mono ?_⟩
    rintro N ⟨h₁,h₂⟩
    have ht := hH.trans (Nat.le_mul_of_pos_right _ (C.denominator N).property)
    have hv := h₂ p (H*(C.denominator N).val) (Nat.le_mul_of_pos_left _ (by omega))
    have hm := h₁ _ le_rfl
    unfold Balance.total at hm
    exact lower_test hm hv (Balance.lower C.haar (C.beta N p) ht)

end Frost
