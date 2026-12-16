import CountExcessRatio

/-! A uniform exponent strictly below one half in a logarithmic window
is equivalent for short purity ratios and excess over the long trace pressure.
The constants in the two tests may differ. -/
noncomputable section
namespace Count
open Filter WilsonStrip YangMills
open scoped Topology

variable {g : GaugeGroup} (C : WilsonFamily g)

def ExcessWindow : Prop :=
  ∃ δ c : ℝ, 0 ≤ δ ∧ δ < 1/2 ∧ 0 < c ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    let H := (C.period p).val/2
    ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ c * Real.log H ∧ excess C N p H t ≤ δ * Real.log H

private theorem dyadic (f : ℕ → ℝ) {t : ℕ} (ht : 0 < t) {a : ℝ} (m : ℕ)
    (h : ∀ u : ℕ, 0 < u → u ≤ 2^m * t → a ≤ 2*f u - f (2*u)) :
    f (2^m * t) ≤ a - 2^m * (a - f t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc] at h
    have ht' : 2^m * t ≤ 2 * (2^m * t) := by omega
    have hi := ih (fun u hu hl => h u hu (hl.trans ht'))
    have hn := h (2^m*t) (by positivity) ht'
    rw [pow_succ', mul_assoc, pow_succ']
    linarith only [hi,hn]

private theorem find_short {N p H t m : ℕ} (hH : 1 < H) (ht : 0 < t)
    (hle : 2^m * t ≤ H) {δ α : ℝ} (hm : α < 2^m * (α - δ))
    (hb : excess C N p H t ≤ δ * Real.log H) :
    ∃ u : ℕ, 0 < u ∧ u ≤ 2^m * t ∧ (Z C N p u)^2 < (H:ℝ)^α * Z C N p (2*u) := by
  by_contra! hn
  have h (u : ℕ) (hu : 0 < u) (hl : u ≤ 2^m * t) :
      α * Real.log H ≤ 2 * excess C N p H u - excess C N p H (2*u) := by
    have hlog := le_of_not_gt (mt (short_iff_log C N p (by omega : 0 < H) hu α).mpr
      (not_lt_of_ge (hn u hu hl)))
    refine hlog.trans_eq ?_
    unfold excess
    push_cast
    ring
  have hi := dyadic _ ht m h
  have h0 := excess_nonneg C N p (by positivity) hle
  have hl := Real.log_pos (show 1 < (H:ℝ) by exact_mod_cast hH)
  linarith only [hi,h0,mul_lt_mul_of_pos_right hm hl,
    mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^m)]

private theorem fits (c : ℝ) :
    ∀ᶠ H : ℕ in atTop, 1 < H ∧ c * Real.log H ≤ (H:ℝ) := by
  have hc : Tendsto (fun H : ℕ => (H:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun H : ℕ => c * Real.log H / H) atTop (𝓝 0) := by
    have hu : Tendsto (fun H : ℕ => Real.log H / H) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hc
    simpa only [← mul_div_assoc, mul_zero] using hu.const_mul c
  filter_upwards [eventually_gt_atTop 1, ht.eventually (gt_mem_nhds zero_lt_one)] with H hH he
  exact ⟨hH, (div_le_iff₀ (by positivity : (0:ℝ) < H)).mp he.le |>.trans_eq (one_mul _)⟩

theorem window_iff_excess : Window C ↔ ExcessWindow C := by
  have hh : Tendsto (fun p => (C.period p).val/2) atTop atTop :=
    half_period (o:=id) strictMono_id C
  constructor
  · rintro ⟨α,c,ha,hα,hc,h⟩
    refine ⟨α,c,ha,hα,hc,(h.and_eventually (hh.eventually (eventually_gt_atTop 0))).mono ?_⟩
    rintro p ⟨hp,hH⟩
    refine hp.mono ?_
    rintro N ⟨t,ht,hl,hs⟩
    exact ⟨t,ht,hl,(excess_le_ratio C N p hH ht).trans
      ((short_iff_log C N p hH ht α).mp hs).le⟩
  rintro ⟨δ,c,hd,hδ,hc,h⟩
  obtain ⟨α,ha,hα⟩ := exists_between hδ
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
    (sub_pos.mpr ha)
  obtain ⟨m,hm⟩ := (ht.eventually (eventually_gt_atTop α)).exists
  let k := (2:ℝ)^m * c
  refine ⟨α,k,hd.trans ha.le,hα,by unfold k; positivity,
    (h.and_eventually (hh.eventually (fits k))).mono ?_⟩
  rintro p ⟨hp,hH,hk⟩
  refine hp.mono ?_
  rintro N ⟨t,ht,hl,hb⟩
  let H := (C.period p).val/2
  have hscale : ((2^m * t : ℕ):ℝ) ≤ k * Real.log H := by
    unfold k
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hle : 2^m * t ≤ H := by exact_mod_cast hscale.trans hk
  obtain ⟨u,hu,hl',hs⟩ := find_short C hH ht hle hm hb
  exact ⟨u,hu,(Nat.cast_le.mpr hl').trans hscale,hs⟩

end Count
