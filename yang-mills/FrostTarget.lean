import FrostStability
import FrostCutoff
import FrostRestricted

/-! The bounded physical scale criterion survives deletion of every
configuration containing a large cluster of high-cost plaquettes. -/
noncomputable section
namespace Frost
open MeasureTheory Filter Pressure YangMills YangMills.Wilson
open scoped WilsonCut

variable {g : GaugeGroup}

def restricted (μ : Measure g.image) (M β : ℝ) (t : ℕ) :=
  let l := Rect.sizes 1 (cube t)
  Real.log (cleanZ μ M β (cutoff l) l)

variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem restricted_bound :
    ∀ᶠ M : ℝ in atTop, ∀ β ≥ 1, ∀ t : ℕ, 2 ≤ t → Real.log β ≤ (t:ℝ) →
      let l := Rect.sizes 1 (cube t)
      0 < cleanZ μ M β (cutoff l) l ∧
      0 ≤ Rect.logZ μ β 1 (cube t) - restricted μ M β t ∧
      Rect.logZ μ β 1 (cube t) - restricted μ M β t ≤ 2/(Fintype.card (Seam.Face l):ℝ) := by
  obtain ⟨M₀,_,h⟩ := clean_loss μ
  filter_upwards [eventually_ge_atTop M₀] with M hm β hb t ht hl
  let l := Rect.sizes 1 (cube t)
  obtain ⟨he,htime,hcard⟩ := cube_scale t ht
  have hd : Real.log β ≤ (l timeAxis).val := by
    rw [htime]
    exact hl.trans (Nat.cast_le.mpr (by omega : t ≤ 2*t))
  have hx := h M hm β hb l he hd (cutoff l) (cutoff_pos l)
  have hf : (2:ℝ) ≤ (Fintype.card (Seam.Face l):ℝ) :=
    (show (2:ℝ) ≤ t by exact_mod_cast ht).trans hcard
  have hz := Rect.positive μ β l
  exact log_loss hz hf ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right (cutoff_small l) hz.le)⟩

theorem restricted_close : ∀ᶠ M : ℝ in atTop, Close μ (restricted μ M) := by
  filter_upwards [restricted_bound μ] with M h β hb t ht hl
  obtain ⟨_,hn,hs⟩ := h β hb t ht hl
  have hcard := (cube_scale t ht).2.2
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨hn,hs.trans (div_le_div_of_nonneg_left (by norm_num) hp hcard)⟩

def Test (C : WilsonFamily g) : Prop :=
  ∃ᶠ M : ℝ in atTop, AtScale C (restricted C.haar M)

theorem test_iff {B : Maxwell.Reference g} {C : WilsonFamily g} (W : WilsonData B C) :
    Test C ↔ Balance.Fixed C := by
  let _ := C.probability
  let _ := C.invariantHaar
  constructor
  · intro ht
    obtain ⟨M,hm,hc⟩ := (ht.and_eventually (restricted_close C.haar)).exists
    exact (stable W hc).mp hm
  · intro h
    exact ((restricted_close C.haar).mono fun _ hc => (stable W hc).mpr h).frequently

theorem target_of_restricted
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧ Test run.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply Balance.target_of_fixed
  intro H hH
  obtain ⟨b,r,hr,hw⟩ := input H hH
  obtain ⟨W,_⟩ := hr.2
  exact ⟨b,r,hr,(test_iff W).mp hw⟩

end Frost
