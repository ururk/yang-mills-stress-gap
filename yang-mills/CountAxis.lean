import CountMoments
import CountVariationEnds
import ThermalPositive
import CutPair

/-! A time transfer majorant for the mixed curvature at every transverse
offset. All three separations avoid coincident insertions. -/
noncomputable section
namespace Count
open Thermal WilsonStrip WilsonCut YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

private theorem scale_curve {f g : ℕ → ℝ} {z : ℝ} {n H : ℕ}
    (hn : 1 ≤ n) (hH : n+3 ≤ H)
    (he : ∀ j, 1 ≤ j → j < H → f j = z * g j) :
    curvature f n = z * curvature g n := by
  unfold curvature
  rw [he n hn (by omega), he (n+1) (by omega) (by omega),
    he (n+2) (by omega) (by omega)]
  ring

theorem common_majorant {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {K M R : Kernel X}
    {H n : ℕ} {A P : ℕ → ℝ} {B D : ℝ}
    (hm : Represents μ K M H A B) (hr : Represents μ K R H A D)
    (hz : 0 < partition μ K H)
    (hp : ∀ j, 1 ≤ j → j < H →
      loop μ id (mixedWord K M R H j) = partition μ K H * P j)
    (hn : 1 ≤ n) (hH : n+3 ≤ H) : |curvature P n| ≤ curvature A n := by
  have ht := mixed_majorant μ hm.positive hm.symmetric hr.symmetric hn hH
  rw [scale_curve hn hH hp, scale_curve hn hH hm.pair, scale_curve hn hH hr.pair,
    abs_mul, abs_of_pos hz] at ht
  apply le_of_mul_le_mul_left _ hz
  linarith only [ht]

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

theorem axis_majorant (L : WilsonData B C) {w : C.Token} (hw : WilsonPair.Reflected C w) :
    ∀ᶠ N : ℕ in atTop, ∀ p H : ℕ, (C.period p).val = 2*H → 6 ≤ H →
      ∀ b : Site (C.period p * C.denominator N), b timeAxis = 0 →
      ∀ n : ℕ, 1 ≤ n → n+3 ≤ H →
        |curvature (spatialMoment C w N p 0 b) n| ≤
          curvature (fun j => corr C w N p (2*j)) n := by
  let _ := C.probability
  filter_upwards [shifted_represents L hw, shifted_mixed L w] with N hr hm p H hp hH b hb n hn he
  have hh : 4 ≤ H := by omega
  exact common_majorant (law C N p) (hr p H hp hh 0 rfl) (hr p H hp hh b hb)
    (positive_partition C N p H (by omega)) (hm p H hp hh 0 b rfl hb) hn he

theorem axis_endpoints (L : WilsonData B C) {w : C.Token} (hw : WilsonPair.Reflected C w) :
    ∀ᶠ N : ℕ in atTop, ∀ p H : ℕ, (C.period p).val = 2*H → 6 ≤ H →
      corr C w N p (2*(H-1)) = corr C w N p 2 ∧
      corr C w N p (2*(H-2)) = corr C w N p 4 := by
  filter_upwards [hw] with N hn p H hp hH
  rw [show 2*(H-1)=2*H-2 by omega, show 2*(H-2)=2*H-4 by omega]
  exact ⟨(corr_symm L hn p hp 2 (by omega)).symm, (corr_symm L hn p hp 4 (by omega)).symm⟩

end Count
