import DualEven
import DualSlope

/-! There is no need to choose a rotated representative on the continuum
quotient. The time-reflected parts of any rotated raw token suffice. -/
noncomputable section
namespace Count
open Thermal WilsonStrip WilsonCut WilsonPair YangMills YangMills.Wilson Filter
open scoped WilsonCut Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

theorem dual_gram (L : WilsonData B C) {v w r s : C.Token} (hv : Reflected C v)
    (hw : Symmetry C v w) (hr : Reflected C r) (hs : Reflected C s) (hparts : Parts L w r s) :
    ∀ᶠ N in atTop, ∀ (p H : ℕ) [NeZero H] (hH : (C.period p).val = 2*H), 6 ≤ H →
      mass (signal (alongDiff C v N p H hH)) ≤ (H:ℝ) * (ends C v r s N p)^2 := by
  filter_upwards [both_majorant L hr hs, axis_endpoints L hr, axis_endpoints L hs,
    swapped_along L hw, even_swap L hv hw, lap_bound L hv]
    with N ha hb hc hd he hf p H _ hH hh
  have hx (n j : ℕ) :
      alongPair C v N p H hH (n:ZMod H) j =
        alongPair C r N p H hH (j:ZMod H) n - alongPair C s N p H hH (j:ZMod H) n := by
    have hi := hparts.along N p H hH (j:ZMod H) n
    rw [he p H hH n j,← hd p H hH n j,← two_mul] at hi
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hi
  obtain ⟨hb₁,hb₂⟩ := hb p H hH hh
  obtain ⟨hc₁,hc₂⟩ := hc p H hH hh
  have h₁ : both C r s N p (H-1) = both C r s N p 1 := by
    unfold both
    rw [hb₁,hc₁]
  have h₂ : both C r s N p (H-2) = both C r s N p 2 := by
    unfold both
    rw [hb₂,hc₂]
  exact linear hh (alongPair C v N p H hH)
    (fun j i => alongPair C r N p H hH j i - alongPair C s N p H hH j i)
    (both C r s N p) _ hx (ha p H hH hh) h₁ h₂ (signal_lap L v N p H hH)
    (hf p H hH hh)

end Count
