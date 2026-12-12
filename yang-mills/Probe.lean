import Mathlib

/-! A countable family of vectors can be tested against a continuous linear operator
by a single convergent superposition, with at most countably many exceptional parameters. -/

namespace Probe

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem summable_probe (f : ℕ → E) (hf : ∀ n, ‖f n‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun n : ℕ => z ^ n • f n) := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (norm_nonneg z) hz) ?_
  intro n
  rw [norm_smul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (hf n)

theorem countable_bad (f : ℕ → E) (hf : ∀ n, ‖f n‖ ≤ 1)
    (P : E →L[ℂ] E) (hp : ∃ n, P (f n) ≠ 0) :
    {z : ℂ | ‖z‖ < 1 ∧ P (∑' n : ℕ, z ^ n • f n) = 0}.Countable := by
  let p : FormalMultilinearSeries ℂ ℂ E :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (f n)
  let F : ℂ → E := fun z => ∑' n : ℕ, z ^ n • f n
  have hF : HasFPowerSeriesOnBall F p 0 1 := by
    refine ⟨?_, one_pos, ?_⟩
    · have h := p.le_radius_of_bound 1 (r := 1) (fun n => by
        simpa only [p, ContinuousMultilinearMap.norm_mkPiRing, NNReal.coe_one,
          one_pow, mul_one] using hf n)
      simpa only [ENNReal.coe_one] using h
    · intro z hz
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one] at hz
      simpa only [p, F, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, zero_add] using (summable_probe f hf hz).hasSum
  have hP := P.comp_hasFPowerSeriesOnBall hF
  have hA : AnalyticOnNhd ℂ (P ∘ F) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    apply hP.analyticOnNhd z
    rwa [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_one]
  have hne : ¬ EqOn (P ∘ F) 0 (Metric.ball (0 : ℂ) 1) := by
    intro he
    have h0 := hP.hasFPowerSeriesAt.eq_zero_of_eventually
      (he.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) one_pos))
    obtain ⟨n, hn⟩ := hp
    apply hn
    have hc := congrArg (fun q : FormalMultilinearSeries ℂ ℂ E => q n 1) h0
    change P (p n 1) = 0 at hc
    simpa only [p, ContinuousMultilinearMap.mkPiRing_apply, Pi.one_apply,
      Finset.prod_const_one, one_smul] using hc
  have hd := (hA.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hne
  have hd' : {z : ℂ | (P ∘ F) z = 0}ᶜ ∈ codiscreteWithin (Metric.ball (0 : ℂ) 1) := hd
  have hc := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin hd')
  apply hc.mono
  intro z hz
  exact ⟨hz.2, by simpa [Metric.mem_ball] using hz.1⟩

end Probe
