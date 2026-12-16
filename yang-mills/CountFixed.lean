import CountExcess

/-! A single temporal size at each volume, fixed before choosing the mesh. -/
noncomputable section
namespace Count
open Filter Thermal WilsonStrip YangMills
open scoped WilsonCut

variable {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ) {H t : ℕ}

def length (c : ℝ) (H : ℕ) : ℕ := ⌊c * Real.log H⌋₊

theorem length_bounds {c : ℝ} (hc : 0 < c) :
    ∀ᶠ H : ℕ in atTop, 2 ≤ length c H ∧ length c H ≤ H ∧
      (length c H : ℝ) ≤ c * Real.log H := by
  have hh : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (Real.tendsto_log_atTop.comp hh).const_mul_atTop hc
  have hu : Tendsto (fun H : ℕ => c * Real.log H / H) atTop (nhds 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hh
    simpa only [Function.comp_def,id_eq,← mul_div_assoc,mul_zero] using h.const_mul c
  filter_upwards [hl.eventually (eventually_ge_atTop 2), hu.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 0] with H h₂ he hp
  change 2 ≤ c * Real.log H at h₂
  have hm := Nat.floor_le (show 0 ≤ c * Real.log H by linarith only [h₂])
  have hk : c * Real.log H < (H:ℝ) := by
    simpa only [one_mul] using (div_lt_iff₀ (by positivity : (0:ℝ) < H)).mp he
  exact ⟨Nat.le_floor (by simpa using h₂),Nat.cast_le.mp (hm.trans hk.le),hm⟩

def FixedTime : Prop :=
  ∃ δ c : ℝ, 0 ≤ δ ∧ δ < 1/2 ∧ 0 < c ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    let H := (C.period p).val/2
    excess C N p H (length c H) ≤ δ * Real.log H

theorem window_iff_fixed : Window C ↔ FixedTime C := by
  rw [window_iff_excess]
  have hh := half_period (o:=id) strictMono_id C
  constructor
  · rintro ⟨δ,c,hd,hd',hc,h⟩
    refine ⟨δ,c,hd,hd',hc,(h.and_eventually (hh.eventually (eventually_gt_atTop 0))).mono ?_⟩
    rintro p ⟨hp,hH⟩
    refine hp.mono ?_
    rintro N ⟨t,ht,hl,hb⟩
    let H := (C.period p).val/2
    have hle : t ≤ length c H := Nat.le_floor hl
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle
    change excess C N p H (length c H) ≤ _
    rw [hk]
    exact (excess_add C N p hH ht k).trans hb
  rintro ⟨δ,c,hd,hd',hc,h⟩
  refine ⟨δ,c,hd,hd',hc,(h.and_eventually (hh.eventually (length_bounds hc))).mono ?_⟩
  rintro p ⟨hp,h₂,_,hl⟩
  exact hp.mono fun N hb => ⟨_,lt_of_lt_of_le (by decide : 0 < 2) h₂,hl,hb⟩

end Count
