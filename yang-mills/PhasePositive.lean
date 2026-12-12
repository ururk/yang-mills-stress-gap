import Reselect

/-! Strict positivity of the energy-density differences, with a common
exponential lower bound and a common finite excitation cutoff over all phases
of the same continuum limit. -/

noncomputable section
namespace PhaseChoice
open YangMills YangMills.Wilson WilsonPair
open Filter Set
open November (source)

variable {g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup}
  {B : Maxwell.Reference (source g)} {C : WilsonFamily (source g)}
  {lattice : WilsonData B C} {values : PeriodPointTable C}
  {o : ℕ → ℕ} {T : Hierarchy C}

/-- The upper ratio estimate for a specified phase bounds its full spectrum. -/
theorem gap_of_ratios (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (i : T.Character) {m : ℝ} (hm : 0 < m)
    (hq : ∀ j, D T (density T) i (j+1) ≤ Real.exp (-m) * D T (density T) i j) :
    Gap P i (StressGap.width m) := by
  obtain ⟨f, σ, hf, ha, _, hs⟩ := phase_smear P i
  obtain ⟨_, hp⟩ := density_pairs P i
  have hd := dominated_of_averages (A := (P.phaseTheory i).2) (P.source i).axioms.w0
    _ hp.laplace σ hs
  have hv := (Spectral.proj_iff (November.energy (P.phaseTheory i).2.energyMomentum)
    (phaseEnergy T (P.phaseTheory i) f) (Spectral.band_meas m)).mpr (band_null_of_ratios i hq _ hd)
  exact StressGap.gap_of_threshold hr (P.source i).axioms (P.source i).translations
    (P.continuedStress i) hf ha hm hv

/-- Vanishing at one time would force every exponential ratio bound. The
reselected phase has an excitation in a finite energy interval, contradicting
the corresponding stress threshold. -/
theorem positive (ho : StrictMono o) (hc : ContinuumLimit lattice values o T)
    (P : Reconstruction.Phases T) (i : T.Character) (j : ℕ) :
    0 < D T (density T) i j := by
  obtain ⟨c, hcpos, he⟩ := (continuum ho hc P i).excited
  let m := c * (6 * Real.cosh 10)
  have hden : 0 < 6 * Real.cosh 10 := mul_pos (by norm_num) (Real.cosh_pos _)
  have hw : StressGap.width m = c := mul_div_cancel_right₀ c hden.ne'
  have hs := (density_moments P).shape
  have hd : Antitone (D T (density T) i) := antitone_nat_of_succ_le (hs.decreasing i)
  by_contra! hj
  apply he
  change Gap P i c
  rw [← hw]
  apply gap_of_ratios hc.reconstruction P i (mul_pos hcpos hden)
  intro n
  by_contra! hn
  have hp := Real.exp_pos (-m)
  have hnpos := (mul_nonneg hp.le (hs.nonneg i n)).trans_lt (hn.trans_le (hs.decreasing i n))
  have hl := (PhaseDecay.propagate _ (hs.logconvex i) hp hnpos le_rfl hn.le j).1
  exact (mul_pos hnpos (pow_pos hp j)).not_ge
    (hl.trans ((hd (Nat.le_add_left j n)).trans hj))

/-- Compactness gives positive minima of the initial value and the first
ratio. Log-convexity propagates both to every subsequent time. -/
theorem uniform_floor (ho : StrictMono o) (hc : ContinuumLimit lattice values o T)
    (P : Reconstruction.Phases T) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ i j, c * r^j ≤ D T (density T) i j ∧
      r * D T (density T) i j ≤ D T (density T) i (j+1) := by
  have hp := positive ho hc P
  have hd := contD hc.reconstruction (density T)
  have hne : (univ : Set T.Character).Nonempty := ⟨T.selected, mem_univ _⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn hne (hd 0).continuousOn
  have hrat := (hd 1).div (hd 0) (fun i => (hp i 0).ne')
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn hne hrat.continuousOn
  have hr := div_pos (hp y 1) (hp y 0)
  refine ⟨_, _, hp x 0, hr, fun i j => ?_⟩
  have h := PhaseDecay.propagate _ ((density_moments P).shape.logconvex i) hr (hp x 0)
    (hx (mem_univ i)) ((le_div_iff₀ (hp i 0)).mp (hy (mem_univ i))) j
  simpa only [zero_add] using h

theorem uniform_lower (ho : StrictMono o) (hc : ContinuumLimit lattice values o T)
    (P : Reconstruction.Phases T) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ i j, c * r^j ≤ D T (density T) i j := by
  obtain ⟨c, r, hp, hr, h⟩ := uniform_floor ho hc P
  exact ⟨c, r, hp, hr, fun i j => (h i j).1⟩

/-- A single finite energy window contains an excitation in each phase.
This sets an upper bound on any spectral gap of these phases. -/
theorem uniform_excitation (ho : StrictMono o) (hc : ContinuumLimit lattice values o T)
    (P : Reconstruction.Phases T) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, (P.phaseTheory i).2.energyMomentum.projection (Spectral.band d) ≠ 0 := by
  obtain ⟨_, r, _, hr, h⟩ := uniform_floor ho hc P
  obtain ⟨d, hd, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hr))).exists
  refine ⟨d, hd, fun i hz => ?_⟩
  obtain ⟨_, hp⟩ := density_pairs P i
  have hub : D T (density T) i 1 ≤ D T (density T) i 0 * Real.exp (-d * (1 : ℕ)) := by
    refine hp.laplace.bound_of_gap (d := d) (fun k => ?_) 1
    apply (Spectral.proj_iff (November.energy (P.phaseTheory i).2.energyMomentum) _
      (Spectral.band_meas d)).mp
    change (P.phaseTheory i).2.energyMomentum.projection _ _ = 0
    rw [hz]
    rfl
  rw [Nat.cast_one, mul_one, mul_comm] at hub
  exact (mul_lt_mul_of_pos_right he (positive ho hc P i 0)).not_ge ((h i 0).2.trans hub)

end PhaseChoice
