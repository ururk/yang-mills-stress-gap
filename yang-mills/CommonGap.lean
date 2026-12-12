import StressGap

/-! The converse requires a uniform gap in all phases. A lower gap
restricted to the selected phase is not used to estimate the mixture. -/
noncomputable section
namespace WilsonPair
open YangMills MeasureTheory Filter
open scoped Topology

namespace LaplaceLimit

theorem bound_of_gap {μ : ℕ → Measure Spacetime} {a : ℕ → ℂ}
    (h : LaplaceLimit μ a) {d : ℝ} (hg : ∀ k, μ k (Spectral.band d) = 0) (j : ℕ) :
    (diff a j).re ≤ (diff a 0).re * Real.exp (-d * (j : ℝ)) := by
  let := h.finite
  have ht (n : ℕ) : Tendsto (fun k => ∫ p, weight n p ∂μ k) atTop (𝓝 (diff a n).re) := by
    simp_rw [fun k => weight_pair (h.positive k) n, diff, Complex.sub_re]
    exact ((h.limit n).sub (h.limit (n+1))).sub ((h.limit (n+1)).sub (h.limit (n+2)))
  apply le_of_tendsto_of_tendsto (ht j) ((ht 0).mul_const _)
  filter_upwards with k
  rw [← integral_mul_const]
  have h0 : ∀ᵐ p ∂μ k, p ∉ Spectral.band d :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hg k)
  refine integral_mono_ae (weight_int (h.positive k) j)
    ((weight_int (h.positive k) 0).mul_const _) ?_
  filter_upwards [h0, h.positive k] with p hp hp'
  rcases hp'.eq_or_lt with he|he
  · simp [weight, ← he]
  have hd : d ≤ YangMills.time p := le_of_not_gt fun hn => hp ⟨he,hn⟩
  have hle : Real.exp (-YangMills.time p)^j ≤ Real.exp (-d * (j : ℝ)) := by
    rw [← Real.exp_nat_mul, mul_comm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) (by positivity))
  change weight j p ≤ weight 0 p * _
  rw [weight, weight, pow_succ', mul_right_comm _ (Real.exp _ ^ j)]
  simpa only [zero_add, pow_one] using
    mul_le_mul_of_nonneg_left hle
      (show 0 ≤ Real.exp (-YangMills.time p) * (1 - Real.exp (-YangMills.time p))^2 by positivity)

end LaplaceLimit

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

def CommonGap (P : Reconstruction.Phases T) (d : ℝ) : Prop :=
  ∀ i : T.Character, (P.phaseTheory i).2.energyMomentum.projection (Spectral.band d) = 0

theorem CommonGap.bound (hr : T.Reconstructed) {P : Reconstruction.Phases T} {d : ℝ}
    (h : CommonGap P d) (j : ℕ) :
    (diff (sample T none (density T)) j).re ≤
      (diff (sample T none (density T)) 0).re * Real.exp (-d * (j : ℝ)) := by
  let _ := hr.normalized
  have hi (k : ℕ) : Integrable (fun i => D T (density T) i k) T.phaseMeasure :=
    (contD hr _ k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← mixtureD hr, ← mixtureD hr, ← integral_mul_const]
  refine integral_mono (hi j) ((hi 0).mul_const _) ?_
  intro i
  obtain ⟨_,hp⟩ := density_pairs P i
  refine hp.laplace.bound_of_gap (d := d) (fun k => ?_) j
  apply (Spectral.proj_iff (November.energy (P.phaseTheory i).2.energyMomentum) _
    (Spectral.band_meas d)).mp
  change (P.phaseTheory i).2.energyMomentum.projection _ _ = 0
  rw [h i]
  rfl

/-- Equivalence for existence of a positive rate. The forward implication
conservatively loses a factor of 6 cosh 10. -/
theorem sparse_iff_common_gap (hr : T.Reconstructed) (P : Reconstruction.Phases T) :
    (∃ m K : ℝ, 0 < m ∧ 0 ≤ K ∧ Sparse T m K) ↔ (∃ d : ℝ, 0 < d ∧ CommonGap P d) := by
  constructor
  · rintro ⟨m, K, hm, _, hw⟩
    exact ⟨_, StressGap.width_pos hm, phase_gap hr P hm hw⟩
  rintro ⟨d, hd, h⟩
  let c := (diff (sample T none (density T)) 0).re
  refine ⟨d, max c 0 * Real.exp d, hd, by positivity, Eventually.frequently ?_⟩
  filter_upwards with j
  rw [mul_assoc, ← Real.exp_add, show d + -d * ((j:ℝ) + 1) = -d * j by ring]
  exact (h.bound hr j).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (Real.exp_pos _).le)

end WilsonPair
