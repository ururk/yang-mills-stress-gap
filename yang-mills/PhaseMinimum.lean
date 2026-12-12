import CommonGap
/-!
Choosing the vacuum after taking the infinite-volume limit.
A different phase may witness each large-separation estimate. The family is
compact in the phase variable. Strict failure of a ratio at the limit phase
would propagate uniformly from a fixed separation on a whole neighborhood.
-/
noncomputable section
open Filter MeasureTheory YangMills
open scoped Topology

namespace PhaseChoice

/-- Either small absolute values or a contraction at arbitrarily late times
suffice. No uniform lower bound on positive amplitudes is needed. -/
theorem select_ratio {X : Type*} [MetricSpace X] [CompactSpace X]
    (D : X → ℕ → ℝ) (hc : ∀ n, Continuous (fun x => D x n))
    (hp : ∀ x n, 0 ≤ D x n) (hd : ∀ x n, D x (n+1) ≤ D x n)
    (hl : ∀ x n, D x (n+1)^2 ≤ D x n * D x (n+2))
    {r K : ℝ} (hr : 0 < r)
    (h : ∃ᶠ j : ℕ in atTop, ∃ x, D x j ≤ K * r^j ∨ D x (j+1) ≤ r * D x j) :
    ∃ x : X, ∀ n : ℕ, D x (n+1) ≤ r * D x n := by
  obtain ⟨j,hj,hx⟩ := exists_seq_forall_of_frequently h
  choose x hx using hx
  obtain ⟨a,u,hu,hau⟩ := CompactSpace.tendsto_subseq x
  refine ⟨a, fun n => ?_⟩
  by_contra! hn
  have ha : 0 < D a n := (mul_nonneg hr.le (hp a n)).trans_lt (hn.trans_le (hd a n))
  obtain ⟨q,hrq,hqa⟩ := exists_between ((lt_div_iff₀ ha).mpr hn)
  have hq := hr.trans hrq
  have hq1 : q ≤ 1 := hqa.le.trans ((div_le_one ha).mpr (hd a n))
  let c := D a n / 2
  have hcp : 0 < c := half_pos ha
  have hcv : ∀ᶠ k in atTop, c < D (x (u k)) n :=
    ((hc n).continuousAt.tendsto.comp hau).eventually (lt_mem_nhds (half_lt_self ha))
  have hrv : ∀ᶠ k in atTop, q * D (x (u k)) n < D (x (u k)) (n+1) :=
    hau.eventually ((isOpen_lt (continuous_const.mul (hc n)) (hc (n+1))).eventually_mem
      ((lt_div_iff₀ ha).mp hqa))
  have ht : Tendsto (fun k : ℕ => c * (q / r) ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr).mpr hrq)).const_mul_atTop hcp
  have hju := hj.comp hu.tendsto_atTop
  obtain ⟨k,hc',hq',hk,hbig⟩ :=
    (hcv.and (hrv.and ((hju.eventually (eventually_ge_atTop n)).and
      ((ht.comp hju).eventually (eventually_gt_atTop K))))).exists
  let N := j (u k)
  have hnN : n ≤ N := hk
  have hb := PhaseDecay.propagate (D (x (u k))) (hl _) hq hcp hc'.le hq'.le (N-n)
  rw [Nat.add_sub_of_le hnN] at hb
  have hL : c * q ^ N ≤ D (x (u k)) N :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq1 (Nat.sub_le N n)) hcp.le).trans hb.1
  rcases hx (u k) with ha'|hb'
  · change K < c * (q/r)^N at hbig
    rw [div_pow, ← mul_div_assoc] at hbig
    exact hbig.not_ge ((div_le_iff₀ (pow_pos hr N)).mpr (hL.trans ha'))
  · exact (mul_lt_mul_of_pos_right hrq ((mul_pos hcp (pow_pos hq N)).trans_le hL)).not_ge
      (hb.2.trans hb')

open WilsonPair
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {m K : ℝ}

/-- At unbounded integers j, some character (allowed to depend on j)
has a small energy-density second difference or a good one-step ratio. -/
def Envelope (T : Hierarchy C) (m K : ℝ) : Prop :=
  ∃ᶠ j : ℕ in atTop, ∃ i : T.Character,
    D T (density T) i j ≤ K * Real.exp (-m * (j:ℝ)) ∨
    D T (density T) i (j+1) ≤ Real.exp (-m) * D T (density T) i j

theorem ratios (hr : T.Reconstructed) (P : Reconstruction.Phases T) (hw : Envelope T m K) :
    ∃ i : T.Character, ∀ j, D T (density T) i (j+1) ≤ Real.exp (-m) * D T (density T) i j := by
  have hs := (density_moments P).shape
  refine select_ratio (D T (density T)) (contD hr _) hs.nonneg hs.decreasing
    hs.logconvex (K := K) (Real.exp_pos _) ?_
  exact hw.mono (fun j hj => by rwa [mul_comm (-m), Real.exp_nat_mul] at hj)

def Gap (P : Reconstruction.Phases T) (i : T.Character) (m : ℝ) : Prop :=
  (P.phaseTheory i).2.energyMomentum.projection (Spectral.band m) = 0

theorem one_gap (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (hm : 0 < m) (hw : Envelope T m K) : ∃ i, Gap P i (StressGap.width m) := by
  obtain ⟨i,hq⟩ := ratios hr P hw
  obtain ⟨f, σ, hf, ha, hσ, hs⟩ := phase_smear P i
  obtain ⟨ρ, hp⟩ := density_pairs P i
  have hd := dominated_of_averages (A := (P.phaseTheory i).2) (P.source i).axioms.w0
    _ hp.laplace σ hs
  have hv := (Spectral.proj_iff (November.energy (P.phaseTheory i).2.energyMomentum)
    (phaseEnergy T (P.phaseTheory i) f) (Spectral.band_meas m)).mpr (band_null_of_ratios i hq _ hd)
  exact ⟨i, StressGap.gap_of_threshold hr (P.source i).axioms (P.source i).translations
    (P.continuedStress i) hf ha hm hv⟩

theorem envelope_iff_gap (hr : T.Reconstructed) (P : Reconstruction.Phases T) :
    (∃ m K, 0 < m ∧ Envelope T m K) ↔ (∃ i d, 0 < d ∧ Gap P i d) := by
  constructor
  · rintro ⟨m,K,hm,hw⟩
    obtain ⟨i,h⟩ := one_gap hr P hm hw
    exact ⟨i,_,StressGap.width_pos hm,h⟩
  rintro ⟨i,d,hd,h⟩
  obtain ⟨_,hp⟩ := density_pairs P i
  refine ⟨d,D T (density T) i 0,hd,Eventually.frequently (Eventually.of_forall fun j =>
    ⟨i, .inl (hp.laplace.bound_of_gap (d := d) (fun k => ?_) j)⟩)⟩
  apply (Spectral.proj_iff (November.energy (P.phaseTheory i).2.energyMomentum) _
    (Spectral.band_meas d)).mp
  change (P.phaseTheory i).2.energyMomentum.projection _ _ = 0
  unfold Gap at h
  rw [h]
  rfl

end PhaseChoice
