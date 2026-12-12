import MirrorBulk
import MirrorChange
import MirrorMove
import MirrorInterior
import SignSlope

/-! The unmarked partition estimate cannot supply the needed small
constant, even when optimized over the outer endpoint. This obstruction
concerns the explicit upper bound, not the underlying covariance. -/
noncomputable section
namespace Mirror
open YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

theorem natural_scale (hg : g.IsSimple) :
    ∀ᶠ β : ℝ in atTop, 0 < β ∧ ∃ v : g.image, β * w v = 1/64 := by
  obtain ⟨a,ha,hs⟩ := small_move hg
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop ((1/64)/a)] with β hβ he
  have hv : (1/64)/β ≤ a := by
    rw [div_le_iff₀ hβ, mul_comm]
    exact (div_le_iff₀ ha).mp he
  obtain ⟨v,hv'⟩ := hs _ ⟨by positivity,hv⟩
  exact ⟨hβ,v,by rw [hv',mul_div_cancel₀ _ hβ.ne']⟩

variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem bulk (hg : g.IsSimple) :
    ∀ᶠ β : ℝ in atTop, ∀ l : Rect.Size, (∀ a, 2 ≤ (l a).val) → ∀ c : ℝ, 0 ≤ c →
      c * ((Fintype.card (Rect.Site l) : ℝ) / factor) ≤
        Real.log (Rect.normalizer μ l (β-c*β)) - Real.log (Rect.normalizer μ l β) := by
  filter_upwards [natural_scale hg] with β h l hl c hc
  obtain ⟨hβ,v,hv⟩ := h
  exact log_floor μ hβ hv (fun x => move_upper hl x v) (fun x => move_lower hl x v) hc

theorem obstruction (hg : g.IsSimple) :
    ∀ᶠ β : ℝ in atTop, ∀ (h : ℕ) [NeZero h], 2 ≤ h → ∀ i : Fin 4, ∀ b c : ℝ, 0 ≤ b → b < c →
      1/30001 < majorant μ β (Seam.box h i) h b c := by
  filter_upwards [bulk μ hg] with β hβ h _ hh i b c hb hc
  have hl : ∀ a, 2 ≤ (Seam.box h i a).val := by
    intro a
    simp [Seam.box,Rect.oriented,Rect.sizes]
  have hp : 0 < h := by omega
  exact (above_threshold hp (Seam.length i)).trans_le
    (majorant_floor μ hb hc hp (hβ _ hl c (hb.trans hc.le)))

theorem running_obstruction {B : Maxwell.Reference g} {C : WilsonFamily g}
    (hg : g.IsSimple) (W : WilsonData B C) (p : ℕ) :
    ∀ᶠ N in atTop, ∀ (h : ℕ) [NeZero h], 2 ≤ h → ∀ i : Fin 4, ∀ b c : ℝ, 0 ≤ b → b < c →
      1/30001 < majorant C.haar (C.beta N p) (Seam.box h i) h b c := by
  let _ := C.probability
  let _ := C.invariantHaar
  have hd : Tendsto (fun N => ((C.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have hl : Tendsto (fun N => Real.log (C.denominator N).val) atTop atTop :=
    Real.tendsto_log_atTop.comp hd
  have ht : Tendsto (fun N => C.beta N p) atTop atTop := by
    apply ((Signs.running W p).pos_mul_atTop (mul_pos (by norm_num) W.positive) hl).congr'
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with N hN
    exact div_mul_cancel₀ _ hN.ne'
  exact ht.eventually (obstruction C.haar hg)

end Mirror
