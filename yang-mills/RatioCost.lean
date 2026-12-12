import RatioTarget

/-! The finite threshold forces the odd degree to grow at least as
(j+1) / q^(j+1). The constant is uniform over the continuum phases and q.
A small last ratio bounds all preceding ratios by log-convexity. -/
noncomputable section
namespace PhaseChoice.Ratio
open YangMills YangMills.Wilson Filter MeasureTheory WilsonPair Set

private lemma previous_ratios {f : ℕ → ℝ} (hp : ∀ n, 0 ≤ f n) (hd : Antitone f)
    (hl : ∀ n, f (n+1)^2 ≤ f n * f (n+2)) {j : ℕ} (hj : 0 < f j)
    {r : ℝ} (hr : 0 ≤ r) (he : f (j+1) ≤ r * f j) :
    f j ≤ f 0 * r^j := by
  have hratio (n : ℕ) (hn : n ≤ j) : f (n+1) ≤ r * f n := by
    induction hn using Nat.decreasingInduction with
    | self => exact he
    | of_succ n hn ih =>
      apply le_of_mul_le_mul_right _ (hj.trans_le (hd hn))
      rw [← sq]
      refine (hl n).trans ?_
      exact (mul_le_mul_of_nonneg_left ih (hp n)).trans_eq (by ring)
  suffices ∀ n ≤ j, f n ≤ f 0 * r^n from this j le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    refine (hratio n (Nat.le_of_succ_le hn)).trans ?_
    exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) hr).trans_eq (by ring)

private lemma first_term {r q : ℝ} (hr : 0 ≤ r) (hle : r ≤ q) (j : ℕ) :
    ((j:ℝ)+1) * (q-r) * r^j ≤ q^(j+1) := by
  induction j with
  | zero => simpa using sub_le_self q hr
  | succ j ih =>
    calc
      _ = ((j:ℝ)+1) * (q-r) * r^j * r + (q-r) * r^(j+1) := by push_cast; ring
      _ ≤ q^(j+1) * r + (q-r) * q^(j+1) := add_le_add (mul_le_mul_of_nonneg_right ih hr)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hle _) (sub_nonneg.mpr hle))
      _ = _ := by ring

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

/-- Uniform bound on the negative part, including an extra inverse linear
factor from the smallness of q minus the last ratio. -/
theorem rdiff_lower_strong (hr : T.Reconstructed) (P : Reconstruction.Phases T) :
    ∃ M : ℝ, 0 < M ∧ ∀ q : ℝ, 0 < q → ∀ i (j : ℕ),
      -(M * q^(j+1) / ((j:ℝ)+1)) ≤ rdiff T q i j := by
  have hs := (density_moments P).shape
  have hne : (univ : Set T.Character).Nonempty := ⟨T.selected, mem_univ _⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn hne
    (contD hr (density T) 0).continuousOn
  let M := D T (density T) x 0 + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (hs.nonneg x 0) zero_lt_one
  refine ⟨M, hM, fun q hq i j => ?_⟩
  by_cases h : 0 ≤ rdiff T q i j
  · exact (neg_nonpos.mpr (by positivity)).trans h
  let f := D T (density T) i
  have hlt : f (j+1) < q * f j := sub_neg.mp (not_le.mp h)
  have hj : 0 < f j := pos_of_mul_pos_right ((hs.nonneg i _).trans_lt hlt) hq.le
  let r := f (j+1) / f j
  have he : r * f j = f (j+1) := div_mul_cancel₀ _ hj.ne'
  have hle : r ≤ q := ((div_lt_iff₀ hj).mpr hlt).le
  have h0 : 0 ≤ r := div_nonneg (hs.nonneg i _) hj.le
  have hi : f 0 ≤ M := (hx (mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  have hb : f j ≤ M * r^j :=
    (previous_ratios (hs.nonneg i) (antitone_nat_of_succ_le (hs.decreasing i))
      (hs.logconvex i) hj h0 he.symm.le).trans (mul_le_mul_of_nonneg_right hi (pow_nonneg h0 _))
  change _ ≤ f (j+1) - q * f j
  rw [← he, ← sub_mul, ← neg_sub q r, neg_mul, neg_le_neg_iff]
  apply (le_div_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr
  calc
    _ ≤ (q-r) * (M * r^j) * ((j:ℝ)+1) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hle)) (by positivity)
    _ = M * (((j:ℝ)+1) * (q-r) * r^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (first_term h0 hle j) hM.le

theorem rdiff_lower (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ i (j : ℕ), -M * q^j ≤ rdiff T q i j := by
  obtain ⟨M, hM, h⟩ := rdiff_lower_strong hr P
  refine ⟨M, hM, fun i j => le_trans ?_ (h q hq i j)⟩
  rw [neg_mul, neg_le_neg_iff]
  exact (div_le_self (by positivity) (by simp)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le h1.le (Nat.le_succ j)) hM.le)

theorem integral_bound (hr : T.Reconstructed) {q x : ℝ} {j k : ℕ}
    (hk : Odd k) (hlower : ∀ i, -x ≤ rdiff T q i j) :
    (∫ i, (1 - rdiff T q i j)^k ∂T.phaseMeasure) ≤ (1+x)^k := by
  let := hr.normalized
  have hi : Integrable (fun i => (1 - rdiff T q i j)^k) T.phaseMeasure :=
    ((continuous_const.sub (continuous_diff hr q j)).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hi (integrable_const ((1+x)^k)) (fun i => hk.pow_le_pow.mpr ?_)).trans_eq ?_
  · linarith only [hlower i]
  · simp

theorem exp_bound (hr : T.Reconstructed) {q x : ℝ} {j k : ℕ}
    (hk : Odd k) (hlower : ∀ i, -x ≤ rdiff T q i j) :
    (∫ i, (1 - rdiff T q i j)^k ∂T.phaseMeasure) ≤ Real.exp ((k:ℝ) * x) := by
  rw [Real.exp_nat_mul]
  refine (integral_bound hr hk hlower).trans (hk.pow_le_pow.mpr ?_)
  rw [add_comm]
  exact Real.add_one_le_exp x

/-- A fixed continuum hierarchy gives one constant for all q and j.
The bound holds for every degree witnessing the nested tail condition. -/
theorem degree_cost_strong (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {q : ℝ} (hq : 0 < q) :
    ∃ M : ℝ, 0 < M ∧ ∀ j k : ℕ, Odd k →
      (∃ᶠ n : ℕ in atTop, ∃ᶠ l : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
        2 ≤ finiteShift C v q j k n (o l) N) →
      ((j:ℝ)+1) * Real.log 2 ≤ (k:ℝ) * M * q^(j+1) := by
  obtain ⟨P⟩ := hc.vacuumSectors
  obtain ⟨M, hM, h⟩ := rdiff_lower_strong hc.reconstruction P
  refine ⟨M, hM, fun j k hk ht => ?_⟩
  have hl : 2 ≤ ∫ i, (1 - rdiff T q i j)^k ∂T.phaseMeasure := by
    apply ge_of_tendsto_of_frequently (finite_shift_limit hf ho hc P hv q j k)
    simp only [frequently_curry_iff]
    exact ht
  have he := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mpr
    (hl.trans (exp_bound hc.reconstruction hk (fun i => h q hq i j)))
  rw [← mul_div_assoc, ← mul_assoc, le_div_iff₀ (by positivity : 0 < (j:ℝ)+1)] at he
  rwa [mul_comm ((j:ℝ)+1)]

theorem degree_cost (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ j k : ℕ, Odd k →
      (∃ᶠ n : ℕ in atTop, ∃ᶠ l : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
        2 ≤ finiteShift C v q j k n (o l) N) →
      Real.log 2 ≤ (k:ℝ) * M * q^j := by
  obtain ⟨M, hM, h⟩ := degree_cost_strong hf ho hc hv hq
  refine ⟨M, hM, fun j k hk ht => ?_⟩
  exact (le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (by simp : 1 ≤ (j:ℝ)+1)).trans
    ((h j k hk ht).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq.le h1.le (Nat.le_succ j)) (by positivity)))

end PhaseChoice.Ratio
