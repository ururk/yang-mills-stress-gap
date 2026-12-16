import DualInformation
import DualTarget

/-! A sufficient condition involving the normalized two-section law of
one rectangular torus, allowing logarithmic growth of its mutual information. -/
noncomputable section
namespace Count
open Filter WilsonStrip WilsonPair YangMills YangMills.Wilson
open scoped WilsonCut

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {run : Construction g}

/-- The cuts have separation 2k in physical units. The shape and coupling
may depend on both indices. The order of the two filters is essential. -/
def LowInfo (C : WilsonFamily g) : Prop :=
  ∃ δ c : ℝ, 0 ≤ δ ∧ δ < 1/4 ∧ 0 < c ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    let H := (C.period p).val/2
    ∃ k : ℕ, 0 < k ∧ 4*k ≤ H ∧ (k:ℝ) ≤ c * Real.log H ∧
      pairInfo C N p H k < δ * Real.log H

theorem window_of_info (ev : ∀ p, Even (C.period p).val) (h : LowInfo C) : Window C := by
  obtain ⟨δ,c,hd,hd',hc,hf⟩ := h
  refine ⟨2*δ,2*c,by positivity,by linarith only [hd'],by positivity,hf.mono ?_⟩
  intro p hp
  let H := (C.period p).val/2
  have hh : (C.period p).val = 2*H :=
    (Nat.mul_div_cancel' (even_iff_two_dvd.mp (ev p))).symm
  refine hp.mono ?_
  rintro N ⟨k,hk,h4,hlen,hi⟩
  change 4*k ≤ H at h4
  change (k:ℝ) ≤ c * Real.log H at hlen
  change pairInfo C N p H k < δ * Real.log H at hi
  have ht : 0 < 2*k := by omega
  refine ⟨2*k,ht,?_,(short_iff_log C N p (H:=H) (by omega) ht _).mpr ?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact mul_le_mul_of_nonneg_left hlen (by norm_num)
  · exact (info_ratio C N p hh hk h4).trans_lt (by rw [mul_assoc (2:ℝ) δ]; exact mul_lt_mul_of_pos_left hi (by norm_num))

theorem boxes_of_info (ev : ∀ p, Even (C.period p).val) (h : LowInfo C) : TwoBoxes C :=
  (box_test C ev).mp (window_of_info ev h)

theorem info_decay (hr : run.Realizes B) (hp : Rotates run.family)
    (h : LowInfo run.family) : Decays run := by
  have ev (p : ℕ) : Even (run.family.period p).val :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (hr.1.periodFour p))
  exact rotated_decays hr hp (window_of_info ev h)

/-- Failure of the stress criterion forces a logarithmic lower bound
uniform over every cut separation in each logarithmic window. -/
theorem info_growth (hr : run.Realizes B) (hp : Rotates run.family) (h : ¬ Decays run)
    {δ c : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/4) (hc : 0 < c) :
    ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      let H := (run.family.period p).val/2
      ∀ k : ℕ, 0 < k → 4*k ≤ H → (k:ℝ) ≤ c * Real.log H →
        δ * Real.log H ≤ pairInfo run.family N p H k := by
  have hh : ¬ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      let H := (run.family.period p).val/2
      ∃ k : ℕ, 0 < k ∧ 4*k ≤ H ∧ (k:ℝ) ≤ c * Real.log H ∧
        pairInfo run.family N p H k < δ * Real.log H :=
    fun hu => h (info_decay hr hp ⟨δ,c,hd,hd',hc,hu⟩)
  refine (not_frequently.mp hh).mono fun p hp' => ?_
  refine (not_frequently.mp hp').mono fun N hN k hk h4 hl => ?_
  exact le_of_not_gt fun hi => hN ⟨k,hk,h4,hl,hi⟩

theorem target_of_info
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (R : Maxwell.Reference (November.source G))
        (X : Construction (November.source G)),
          X.Realizes R ∧ Rotates X.family ∧ LowInfo X.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_one_decay
  intro G hg
  obtain ⟨R,X,hr,hs,hi⟩ := input G hg
  exact ⟨R,X,hr,info_decay hr hs hi⟩

end Count
