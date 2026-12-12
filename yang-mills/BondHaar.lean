import MirrorMove

/-! In a simple gauge group the Wilson trace cost takes infinitely
many values. Haar probability gives the identity zero mass, so a
single plaquette Laplace transform vanishes at large coupling. -/
noncomputable section
namespace Bond
open MeasureTheory Filter
open YangMills (GaugeGroup)
open scoped Topology WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem ae_ne_one (hg : g.IsSimple) : ∀ᵐ v ∂μ, v ≠ (1 : g.image) := by
  have hi : (Set.univ : Set g.image).Infinite := by
    obtain ⟨a,ha,hm⟩ := Mirror.small_move hg
    intro hf
    apply Set.Icc_infinite ha
    refine (hf.image (Mirror.w (g:=g))).subset fun b hb => ?_
    obtain ⟨v, hv⟩ := hm b hb
    exact ⟨v, Set.mem_univ v, hv⟩
  have hz : μ {(1 : g.image)} = 0 := by
    by_contra hn
    exact (measure_ne_top μ Set.univ) (hi.meas_eq_top
      ⟨_, hn, fun x _ => (Measure.haar_singleton μ x).ge⟩)
  rw [ae_iff]
  simp only [not_not]
  exact hz

theorem small_haar (hg : g.IsSimple) {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ (∫ v, Real.exp (-k * Mirror.w v) ∂μ) < ε := by
  have hc : Continuous (Mirror.w (g:=g)) := by
    have ht : Continuous (fun u : g.image => u.val.val) :=
      continuous_id.subtype_val.subtype_val
    exact continuous_const.sub ((Complex.continuous_re.comp ht.matrix_trace).div_const _)
  let F (n : ℕ) (v : g.image) := Real.exp (-(n:ℝ) * Mirror.w v)
  have ht : Tendsto (fun n => ∫ v, F n v ∂μ) atTop (𝓝 (0:ℝ)) := by
    have hl : ∀ᵐ v ∂μ, Tendsto (fun n => F n v) atTop (𝓝 ((fun _ => (0:ℝ)) v)) := by
      filter_upwards [ae_ne_one μ hg] with v hv
      simpa only [F, neg_mul, Function.comp_def] using
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const (Mirror.w_pos hv)))
    have hm (n) : AEStronglyMeasurable (F n) μ :=
      ((continuous_const.mul hc).rexp).aestronglyMeasurable
    have hb (n) : ∀ᵐ v ∂μ, ‖F n v‖ ≤ 1 := ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Mirror.w_nonneg v))
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f:=fun _ => (0:ℝ)) (fun _ => 1) hm (integrable_const _) hb hl
  obtain ⟨n, hn, hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gt_mem_nhds he))).exists
  exact ⟨n, by exact_mod_cast hn, hsmall⟩

end Bond
