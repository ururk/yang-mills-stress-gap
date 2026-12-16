import CountFixed
import CountBox
import CountAxes

/-! A two-box test specified entirely by unmarked Wilson integrals.
The shorter temporal length depends only on the volume, before mesh selection. -/
noncomputable section
namespace Count
open Filter WilsonStrip YangMills YangMills.Wilson
open scoped WilsonCut

variable {g : GaugeGroup} (C : WilsonFamily g)

def logBox (N p H j : ℕ) : ℝ :=
  Real.log (Rect.normalizer C.haar (box (C.denominator N) H j) (C.beta N p))

def TwoBoxes : Prop :=
  ∃ δ c : ℝ, 0 ≤ δ ∧ δ < 1/2 ∧ 0 < c ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    let H := (C.period p).val/2
    let t := length c H
    logBox C N p H t - (t:ℝ) / H * logBox C N p H H ≤ δ * Real.log H

theorem box_test (ev : ∀ p, Even (C.period p).val) : Window C ↔ TwoBoxes C := by
  rw [window_iff_fixed]
  have hh := half_period (o:=id) strictMono_id C
  have he (c : ℝ) (hc : 0 < c) : ∀ᶠ p in atTop, ∀ N,
      let H := (C.period p).val/2
      let t := length c H
      excess C N p H t = logBox C N p H t - (t:ℝ) / H * logBox C N p H H := by
    filter_upwards [hh.eventually (length_bounds hc)] with p hl N
    let H := (C.period p).val/2
    have hp : (C.period p).val = 2*H :=
      (Nat.mul_div_cancel' (even_iff_two_dvd.mp (ev p))).symm
    have ht : 1 ≤ length c H := (by decide : 1 ≤ 2).trans hl.1
    dsimp only [excess,logBox]
    rw [box_eq C N p hp ht hl.2.1,box_eq C N p (t:=H) hp (ht.trans hl.2.1) le_rfl]
  constructor
  · rintro ⟨δ,c,hd,hd',hc,h⟩
    refine ⟨δ,c,hd,hd',hc,(h.and_eventually (he c hc)).mono ?_⟩
    rintro p ⟨hp,heq⟩
    exact hp.mono fun N hN => (heq N).symm.trans_le hN
  rintro ⟨δ,c,hd,hd',hc,h⟩
  refine ⟨δ,c,hd,hd',hc,(h.and_eventually (he c hc)).mono ?_⟩
  rintro p ⟨hp,heq⟩
  exact hp.mono fun N hN => (heq N).trans_le hN

theorem target_of_boxes
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (F : WilsonFamily (November.source G)), WithAxes B F ∧ TwoBoxes F) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_axes
  intro G hG
  obtain ⟨B,F,hf,h⟩ := input G hG
  have ev (p : ℕ) : Even (F.period p).val :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (hf.1.periodFour p))
  exact ⟨B,F,hf,(box_test F ev).mpr h⟩

end Count
