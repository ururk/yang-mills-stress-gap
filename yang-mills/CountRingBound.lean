import CountRing
import CountVariationTransfer
import CountContrastFour
import CountAxis

/-! Control the exceptional entries of the contrast Gram matrix by
the diagonal curvature of one fixed spatial difference. -/
noncomputable section
namespace Count
open Thermal WilsonStrip YangMills YangMills.Wilson WilsonPair Filter
open scoped WilsonCut

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

theorem lap_bound_at (L : WilsonData B C) {v : C.Token} (hv : Reflected C v) :
    ∀ᶠ N in atTop, ∀ (p H : ℕ) (hH : (C.period p).val = 2*H), 4 ≤ H →
      ∀ x : ZMod H, |lap (fun k => curvature (alongPair C v N p H hH k) 1) x| ≤
        curvature (pairDiff C v N p 0 (hop C N p) 0 (hop C N p)) 1 := by
  let _ := C.probability
  filter_upwards [translated_represents L hv, mixed_contrast L v] with N hr hm p H hH hh x
  let u := atSite C N p H hH
  have hu (i : ZMod H) : u i timeAxis = 0 := atSite_time C N p H hH i
  have h₀ (i : ZMod H) : (0 + u i) timeAxis = 0 := by rw [zero_add, hu]
  have h₁ (i : ZMod H) : (hop C N p + u i) timeAxis = 0 := by
    rw [Pi.add_apply, hop_time, hu, zero_add]
  have hs := signal_lap L v N p H hH 0 x
  rw [sub_zero] at hs
  rw [← hs,signal]
  have hrep (i : ZMod H) :=
    hr p H hH hh 0 (hop C N p) (u i) rfl (hop_time C N p) (hu i)
  exact common_majorant (law C N p) (hrep 0) (hrep x)
    (positive_partition C N p H (by omega))
    (hm p H hH hh _ _ _ _ (h₀ 0) (h₁ 0) (h₀ x) (h₁ x))
    le_rfl hh

theorem lap_bound (L : WilsonData B C) {v : C.Token} (hv : Reflected C v) :
    ∀ᶠ N in atTop, ∀ (p H : ℕ) (hH : (C.period p).val = 2*H), 6 ≤ H →
      ∀ x : ZMod H, |lap (fun k => curvature (alongPair C v N p H hH k) 1) x| ≤
        curvature (pairDiff C v N p 0 (hop C N p) 0 (hop C N p)) 1 := by
  filter_upwards [lap_bound_at L hv] with N hN p H hH hh
  exact hN p H hH (by omega)

end Count
