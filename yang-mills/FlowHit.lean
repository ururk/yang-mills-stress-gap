import Mathlib

/-! First passage of a continuous pressure defect and the derivative forced by
a crossing after the same-coupling doubling step. No monotonicity is assumed. -/

namespace Flow
open Set

theorem first_hit {f : ℝ → ℝ} (h : Continuous f) (h0 : f 0 = 0)
    (hb : ∃ x : ℝ, 0 < x ∧ 1/1000 < f x) :
    ∃ b : ℝ, 0 < b ∧ f b = 1/1000 ∧ ∀ x ∈ Set.Ico 0 b, f x < 1/1000 := by
  obtain ⟨r, hr, hf⟩ := hb
  have hstart : f 0 < 1/1000 := by rw [h0]; norm_num
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hr.le h.continuousOn ⟨hstart.le, hf.le⟩
  have hcomp : IsCompact (Icc 0 r ∩ {x | f x = 1/1000}) :=
    isCompact_Icc.inter_right (isClosed_eq h continuous_const)
  obtain ⟨b, ⟨⟨hb₀, hbr⟩, hfb⟩, hmin⟩ := hcomp.exists_isLeast ⟨y, hy, he⟩
  change f b = 1/1000 at hfb
  refine ⟨b, lt_of_le_of_ne hb₀ (fun heq => ?_), hfb, ?_⟩
  · exact hstart.ne ((congrArg f heq).trans hfb)
  · rintro x ⟨hx, hxb⟩
    by_contra! hh
    obtain ⟨u, ⟨hu, hux⟩, hu'⟩ := intermediate_value_Icc hx h.continuousOn ⟨hstart.le, hh⟩
    exact (hux.trans_lt hxb).not_ge
      (hmin ⟨⟨hu, hux.trans (hxb.le.trans hbr)⟩, hu'⟩)

theorem spike {f v : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (ha : f a ≤ 48/100000) (hb : f b = 1/1000)
    (hpre : ∀ x ∈ Set.Ico a b, f x < 1/1000) (hd : ∀ x, HasDerivAt f (v x) x) :
    ∃ x ∈ Set.Ioo a b, 48/100000 < f x ∧ f x < 1/1000 ∧ 13/25000 ≤ v x * (b-a) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hcomp : IsCompact (Icc a b ∩ {x | f x ≤ 48/100000}) :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨c, ⟨⟨hac, hcb⟩, hfc⟩, hmax⟩ :=
    hcomp.exists_isGreatest ⟨a, ⟨le_rfl, h.le⟩, ha⟩
  change f c ≤ 48/100000 at hfc
  have hlt : c < b := lt_of_le_of_ne hcb (by rintro rfl; linarith)
  obtain ⟨x, ⟨hcx, hxb⟩, hv⟩ := exists_hasDerivAt_eq_slope f v hlt hc.continuousOn
    (fun t _ => hd t)
  have hax := hac.trans_lt hcx
  refine ⟨x, ⟨hax, hxb⟩, ?_, hpre x ⟨hax.le, hxb⟩, ?_⟩
  · exact lt_of_not_ge fun hx => hcx.not_ge (hmax ⟨⟨hax.le, hxb.le⟩, hx⟩)
  · have hp : 0 < v x := hv.symm ▸ div_pos (by linarith) (sub_pos.mpr hlt)
    have he := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hv
    exact le_trans (show 13/25000 ≤ v x * (b - c) by linarith)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hac b) hp.le)

end Flow
