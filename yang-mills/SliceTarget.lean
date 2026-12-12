import SlicePressure

/-! A test on the unmodified Wilson law. Failure forces a quantitative
dependence between the slices on one of the four boxes. -/
noncomputable section
namespace Slice
open scoped WilsonCut
open YangMills YangMills.Wilson MeasureTheory Filter Physical

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)

def Small (h : ℕ+) : Prop := ∀ i, 1 - score μ β h i ≤ 1/60001

variable [μ.IsHaarMeasure] (h : ℕ+)

theorem witness (hx : 1/1000 < Physical.drop μ β (2*h.val)) :
    ∃ i, 1/60001 < 1 - score μ β h i := by
  by_contra! he
  exact hx.not_ge (affinity_test μ β h he)

theorem info_witness (hx : 1/1000 < Physical.drop μ β (2*h.val)) :
    ∃ i, 1/30000 < information μ β h i := by
  by_contra! he
  exact hx.not_ge (info_test μ β h he)

private theorem scalar_lower (a : Fin 4 → ℝ) (h0 : ∀ j, 0 ≤ a j) (i : Fin 4) :
    a i ≤ 8 * a 0 + 4 * a 1 + 2 * a 2 + a 3 := by
  fin_cases i
  · change a 0 ≤ _
    linarith only [h0 0,h0 1,h0 2,h0 3]
  · change a 1 ≤ _
    linarith only [h0 0,h0 1,h0 2,h0 3]
  · change a 2 ≤ _
    linarith only [h0 0,h0 1,h0 2,h0 3]
  · change a 3 ≤ _
    linarith only [h0 0,h0 1,h0 2,h0 3]

theorem score_le_drop (i : Fin 4) : 1 - score μ β h i ≤ Physical.drop μ β (2*h.val) := by
  let f := Rect.logZ μ β h
  let a (j : Fin 4) := -Real.log (ratio μ β h j)
  have h0 (j : Fin 4) : 0 ≤ a j := by
    have hh := state μ β h j
    have he : 0 ≤ -Real.log (score μ β h j) := neg_nonneg.mpr
      (Real.log_nonpos (affinity_pos hh).le (sandwich hh).2.1)
    exact he.trans (axis_comparison μ β h j).1
  have he (j : Fin 4) : 2*f (Seam.step 2 j) - f (Pressure.doubleAt (Seam.step 2 j) j) =
      a j := identity μ β h j
  have t0 : Seam.step 2 0 = Pressure.cube 2 := by funext j; fin_cases j <;> rfl
  have t1 : Pressure.doubleAt (Seam.step 2 0) 0 = Seam.step 2 1 := by funext j; fin_cases j <;> rfl
  have t2 : Pressure.doubleAt (Seam.step 2 1) 1 = Seam.step 2 2 := by funext j; fin_cases j <;> rfl
  have t3 : Pressure.doubleAt (Seam.step 2 2) 2 = Seam.step 2 3 := by funext j; fin_cases j <;> rfl
  have t4 : Pressure.doubleAt (Seam.step 2 3) 3 = Pressure.cube (2*2) := by
    funext j; fin_cases j <;> rfl
  have h1 := he 0
  have h2 := he 1
  have h3 := he 2
  have h4 := he 3
  rw [t1,t0] at h1
  rw [t2] at h2
  rw [t3] at h3
  rw [t4] at h4
  apply ((logs (show 0 < score μ β h i from affinity_pos (state μ β h i))).1.trans
    (axis_comparison μ β h i).1).trans
  rw [← Physical.scale_test μ β h (by decide : 2 ≤ 2)]
  change a i ≤ 16*f (Pressure.cube 2) - f (Pressure.cube (2*2))
  exact (scalar_lower a h0 i).trans (by linarith only [h1,h2,h3,h4])

variable {G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
    {B : Maxwell.Reference (November.source G)} {run : Construction (November.source G)}

theorem short_scale (hr : run.Realizes B) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      ∀ d : ℕ+, ((2*d.val:ℕ):ℝ) ≤ a * (run.family.denominator N).val →
      ∃ i, 1/60001 < 1 - @score _ run.family.haar run.family.probability (run.family.beta N p) d i := by
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  obtain ⟨a,ha,he⟩ := no_early_test hr
  refine ⟨a,ha,?_⟩
  filter_upwards [he] with p hp
  filter_upwards [hp] with N hn d hd
  exact witness _ _ d (lt_of_not_ge fun hs =>
    hn ⟨2*d.val,Nat.le_mul_of_pos_right _ d.property,hd,hs⟩)

theorem target_of_affinity
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧
        ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
          ∃ d : ℕ+, ((2*d.val:ℕ):ℝ) ≤ K * (run.family.denominator N).val ∧
            @Small _ run.family.haar run.family.probability (run.family.beta N p) d) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_window
  intro G hG
  obtain ⟨B,run,hr,K,hK,h⟩ := input G hG
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  refine ⟨B,run,hr,K,hK,direct (h.mono fun p hp => hp.mono ?_)⟩
  rintro N ⟨m,hm,hb⟩
  exact ⟨2*m.val,Nat.le_mul_of_pos_right _ m.property,hm,affinity_test _ _ _ hb⟩

end Slice
