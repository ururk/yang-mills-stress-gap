import SliceRate

/-! An algebraic decay test at fixed physical sizes. The prefactor
is allowed to grow linearly with the inverse lattice spacing. -/
noncomputable section
namespace Slice
open scoped WilsonCut
open YangMills YangMills.Wilson MeasureTheory Filter Physical

theorem fourth_power {g : GaugeGroup} (μ : Measure g.image) (β : ℝ)
    (h D : ℕ+) {C : ℝ} (hC : 0 ≤ C)
    (hs : 384000*C*D.val ≤ (h.val:ℝ))
    (hE : Envelope μ β h (C*D.val/(h.val:ℝ)^4)) : LocalTest μ β h := by
  apply weaken μ β h hE
  intro i
  have hp : 0 < (h.val:ℝ) := Nat.cast_pos.mpr h.property
  have hn : 0 < ((boundary h i).card:ℝ) := by
    rw [boundary_card_eq]
    have := h.property
    positivity
  have hc : ((boundary h i).card:ℝ) ≤ 1536*(h.val:ℝ)^3 := by
    exact_mod_cast boundary_card_le h i
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ C * D.val * (250*(1536*(h.val:ℝ)^3)) := by gcongr
    _ = 384000*C*D.val*(h.val:ℝ)^3 := by ring
    _ ≤ (h.val:ℝ)*(h.val:ℝ)^3 := by gcongr
    _ = _ := by ring

theorem target_of_power
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ r : ℕ+ in atTop, ∃ᶠ p in atTop, ∃ᶠ N in atTop,
          let D := run.family.denominator N
          Envelope run.family.haar (run.family.beta N p) (r*D)
            (C * D.val / ((r*D).val:ℝ)^4)) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_local
  intro G hG
  obtain ⟨B,run,hr,C,hC,h⟩ := input G hG
  obtain ⟨n,hn⟩ := exists_nat_gt (384000*C)
  obtain ⟨r,hp,hrn⟩ := (h.and_eventually (eventually_ge_atTop (⟨n+1,by omega⟩ : ℕ+))).exists
  have hnr : 384000*C ≤ (r.val:ℝ) :=
    hn.le.trans (Nat.cast_le.mpr (Nat.le_trans (Nat.le_succ n) hrn))
  have hrp : 0 < (r.val:ℝ) := Nat.cast_pos.mpr r.property
  refine ⟨B,run,hr,2*r.val,by positivity,hp.mono fun p hN => hN.mono ?_⟩
  intro N hE
  let D := run.family.denominator N
  refine ⟨r*D,?_,fourth_power _ _ _ D hC ?_ hE⟩
  · change ((2*(r.val*D.val):ℕ):ℝ) ≤ 2*r.val*D.val
    push_cast
    exact (mul_assoc _ _ _).symm.le
  · change 384000*C*D.val ≤ ((r.val*D.val:ℕ):ℝ)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hnr (Nat.cast_nonneg _)

end Slice
