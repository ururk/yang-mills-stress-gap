import FlowHit
import FlowEnergy
import FlowGrowth

/-! Advance a pressure test from one lattice size to the next while
raising the coupling. Only a one-sided response bound in a short band
of values of the test is used. -/
noncomputable section
namespace Flow
open MeasureTheory YangMills Physical

variable {g : GaugeGroup} (μ : Measure g.image)

def Passes (t : ℕ) (a : ℝ) : Prop :=
  ∀ β ∈ Set.Icc 0 a, Physical.drop μ β t ≤ 1/1000

def Band (t : ℕ) (β : ℝ) : Prop :=
  48/100000 < Physical.drop μ β t ∧ Physical.drop μ β t < 1/1000

def Control (t : ℕ) (a b : ℝ) : Prop :=
  ∀ β ∈ Set.Ioo a b, Band μ t β → response μ t β * (b-a) ≤ 13/25000

variable [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem continuous_drop {t : ℕ} (ht : 2 ≤ t) :
    Continuous (fun β => Physical.drop μ β t) :=
  continuous_iff_continuousAt.mpr fun β => (derivative μ ht β).continuousAt

theorem improve {t : ℕ} (ht : 2 ≤ t) {β : ℝ} (h : Physical.drop μ β t ≤ 1/1000) :
    Physical.drop μ β (2*t) ≤ 48/100000 := by
  have hn : 0 ≤ Physical.drop μ β t := by
    have hv := Pressure.delta_pos (Rect.pressure_law μ β 1) ht
    rw [Pressure.cube_delta _ ht] at hv
    exact hv
  have hd : Physical.drop μ β (2*t) ≤ 480 * (Physical.drop μ β t)^2 :=
    Pressure.measured_double μ β 1 ht h
  nlinarith

theorem advance {t : ℕ} (ht : 2 ≤ t) {a b : ℝ} (ha : 0 ≤ a)
    (h : Passes μ t a) (hc : Control μ (2*t) a b) :
    Passes μ (2*t) b := by
  rintro β ⟨hβ,hb⟩
  by_contra! bad
  have hu := show 2 ≤ 2*t by omega
  have hp : 0 < β := lt_of_le_of_ne hβ (by
    rintro rfl
    rw [zero] at bad
    norm_num at bad)
  obtain ⟨y,hy,he,hl⟩ := first_hit (continuous_drop μ hu) (zero μ _) ⟨β,hp,bad⟩
  have hyb : y < β := by
    rcases lt_trichotomy y β with h'|rfl|h'
    · exact h'
    · exact (bad.ne he.symm).elim
    exact (bad.asymm (hl β ⟨hβ,h'⟩)).elim
  have hay : a < y := by
    by_contra! hn
    have h' := improve μ ht (h y ⟨hy.le,hn⟩)
    change Physical.drop μ y (2*t) = _ at he
    linarith
  obtain ⟨x,⟨hax,hxy⟩,h1,h2,h3⟩ := spike hay (improve μ ht (h a ⟨ha,le_rfl⟩))
    he (fun x hx => hl x ⟨ha.trans hx.1,hx.2⟩) (derivative μ hu)
  have hx := hc x ⟨hax,hxy.trans (hyb.trans_le hb)⟩ ⟨h1,h2⟩
  have hr : 0 < response μ (2*t) x := pos_of_mul_pos_left (by linarith : 0 <
    response μ (2*t) x * (y-a)) (sub_nonneg.mpr hay.le)
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_right (hyb.trans_le hb) a) hr).not_ge
    (hx.trans h3)

end Flow
