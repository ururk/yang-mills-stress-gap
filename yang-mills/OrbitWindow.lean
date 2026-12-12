import OrbitPressure
import OrbitWeak

/-! Uniformity in the prescribed period permits the cutoff to be
applied inside both frequent quantifiers of the physical test. -/
noncomputable section
namespace Orbit
open YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

theorem running_fits (W : WilsonData B C) :
    ∀ᶠ N in atTop, ∀ p, Fits C.haar (C.beta N p) := by
  let _ := C.probability
  let _ := C.invariantHaar
  obtain ⟨b,hb⟩ := eventually_atTop.1 (fits_late C.haar)
  filter_upwards [late_beta W b] with N hN p
  exact hb _ (hN p)

def LimitedAt (C : WilsonFamily g) (K : ℝ) (N p : ℕ) : Prop :=
  ∃ t : ℕ, 2 ≤ t ∧ (t:ℝ) ≤ K * (C.denominator N).val ∧
    sublevel C.haar (C.beta N p) t ≤ 1/2000

def Window (C : WilsonFamily g) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop, LimitedAt C K N p

theorem window_iff (W : WilsonData B C) :
    Window C ↔ ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      Physical.PassAt C.haar (C.beta N p) (C.denominator N) K := by
  let _ := C.probability
  let _ := C.invariantHaar
  constructor
  · rintro ⟨K,hK,h⟩
    refine ⟨K,hK,h.mono fun p hp => (hp.and_eventually (running_fits W)).mono ?_⟩
    rintro N ⟨⟨t,ht,hu,hs⟩,hf⟩
    exact ⟨t,ht,hu,recover _ _ (hf p) hs⟩
  · rintro ⟨K,hK,h⟩
    refine ⟨2*K,by positivity,h.mono fun p hp => (hp.and_eventually (running_fits W)).mono ?_⟩
    rintro N ⟨⟨t,ht,hu,hs⟩,hf⟩
    refine ⟨2*t,by omega,?_,repeat_test _ _ (hf p) ht hs⟩
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)

theorem running_discard (W : WilsonData B C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p, 0 < C.beta N p ∧
      ∀ l : Rect.Size, density C.haar l (C.beta N p) / width (C.beta N p) < ε := by
  let _ := C.probability
  let _ := C.invariantHaar
  obtain ⟨b,hb⟩ := eventually_atTop.1 (discard C.haar he)
  filter_upwards [late_beta W b] with N hN p
  exact hb _ (hN p)

def LowAt (C : WilsonFamily g) (K : ℝ) (N p : ℕ) : Prop :=
  ∃ h : ℕ+, ((2*h.val:ℕ):ℝ) ≤ K * (C.denominator N).val ∧
    ∀ i, @low _ C.haar C.probability (C.beta N p) h i ≤ 1/120002

theorem low_to_full (W : WilsonData B C) (K : ℝ) :
    ∀ᶠ N in atTop, ∀ p, LowAt C K N p →
      Physical.PassAt C.haar (C.beta N p) (C.denominator N) K := by
  let _ := C.probability
  let _ := C.invariantHaar
  filter_upwards [running_discard W (show (0:ℝ) < 1/120002 by norm_num)] with N hn p hp
  obtain ⟨h,hh,hu⟩ := hp
  exact ⟨2*h.val,Nat.le_mul_of_pos_right _ h.property,hh,low_pass _ _ h (hn p).1 (hn p).2 hu⟩

end Orbit
