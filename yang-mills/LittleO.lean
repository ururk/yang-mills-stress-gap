import Moments

/-!
The first weighted moment of the second differences is finite. Monotonicity
turns convergence of the weighted tails into little-o at inverse square scale.
The physical separation of sample n is n+1.
-/
noncomputable section
namespace WilsonPair
open YangMills MeasureTheory Filter
open scoped Topology

private lemma weighted_summable (A : ℕ → ℂ) (ha : ∀ j, 0 ≤ (A j).re)
    (hm : ∀ j, (A (j+1)).re ≤ (A j).re) (hd : ∀ j, 0 ≤ (diff A j).re) :
    Summable (fun j : ℕ => ((j:ℝ)+1) * (diff A j).re) := by
  apply summable_of_sum_range_le (c := (A 0).re) (fun j => mul_nonneg (by positivity) (hd j))
  intro n
  simpa only [diff, Complex.sub_re] using weighted_bound (fun j => (A j).re) ha hm n

private lemma square_little_o (d : ℕ → ℝ) (hpos : ∀ j, 0 ≤ d j) (hdec : Antitone d)
    (hs : Summable (fun j : ℕ => ((j:ℝ)+1) * d j)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * d n) atTop (𝓝 0) := by
  let w (j : ℕ) := ((j:ℝ)+1) * d j
  have hl : Tendsto (fun n => ∑ j ∈ Finset.range n, w j) atTop (𝓝 (∑' j, w j)) :=
    hs.hasSum.tendsto_sum_nat
  have ht : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (2*m)] with n hn
    omega
  have htail : Tendsto (fun n : ℕ =>
      4 * ((∑ j ∈ Finset.range (n+1), w j) - ∑ j ∈ Finset.range (n/2), w j))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, mul_zero] using
      ((hl.comp (tendsto_add_atTop_nat 1)).sub (hl.comp ht)).const_mul (4 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
    (fun n => mul_nonneg (sq_nonneg _) (hpos n)) ?_
  intro n
  dsimp only
  rw [← Finset.sum_Ico_eq_sub _ (by omega : n / 2 ≤ n+1)]
  let c := ((n:ℝ)+1)/2
  have hc : 0 ≤ c := by unfold c; positivity
  have hlow : c ≤ ((n+1-n/2 : ℕ):ℝ) := by
    have hh : (n:ℝ)+1 ≤ 2*((n+1-n/2:ℕ):ℝ) := by
      exact_mod_cast (show n+1 ≤ 2*(n+1-n/2) by omega)
    unfold c
    linarith
  calc
    _ = 4 * (c * (c * d n)) := by unfold c; ring
    _ ≤ 4 * (((n+1-n/2 : ℕ):ℝ) * (c * d n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlow (mul_nonneg hc (hpos n)))
        (by norm_num)
    _ = 4 * ∑ _j ∈ Finset.Ico (n/2) (n+1), c * d n := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_Ico] at hj
      have h1 : c ≤ (j:ℝ)+1 := by
        have hh : (n:ℝ)+1 ≤ 2*((j:ℝ)+1) := by
          exact_mod_cast (show n+1 ≤ 2*(j+1) by omega)
        unfold c
        linarith
      exact mul_le_mul h1 (hdec (by omega : j ≤ n)) (hpos n) (by positivity)

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {u : T.Tag}

private lemma moments_first (h : Moments T u) (i : T.Character) :
    (∀ j, 0 ≤ (sample T (some i) u j).re) ∧
    (∀ j, (sample T (some i) u (j+1)).re ≤ (sample T (some i) u j).re) := by
  obtain ⟨μ, hf, hμ⟩ := h i
  have hi (n : ℕ) : Integrable (fun x : Interval => (x:ℝ)^n) μ :=
    (continuous_subtype_val.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · intro j
    rw [hμ]
    exact integral_nonneg fun x => pow_nonneg x.property.1 _
  · intro j
    rw [hμ, hμ]
    apply integral_mono (hi _) (hi _)
    intro x
    change (x : ℝ)^(j+1) ≤ (x : ℝ)^j
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg x.property.1 _) x.property.2

theorem Moments.phase_summable (h : Moments T u) (i : T.Character) :
    Summable (fun j : ℕ => ((j:ℝ)+1) * D T u i j) :=
  weighted_summable (sample T (some i) u) (moments_first h i).1 (moments_first h i).2
    (h.shape.nonneg i)

theorem Moments.phase_little_o (h : Moments T u) (i : T.Character) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * D T u i n) atTop (𝓝 0) :=
  square_little_o _ (h.shape.nonneg i) (antitone_nat_of_succ_le (h.shape.decreasing i))
    (h.phase_summable i)

private lemma mixture_positive (h : Moments T u) (hr : T.Reconstructed) (j : ℕ) :
    0 ≤ (diff (sample T none u) j).re := by
  rw [← mixtureD hr]
  exact integral_nonneg (fun i => h.shape.nonneg i j)

theorem Moments.summable (h : Moments T u) (hr : T.Reconstructed) :
    Summable (fun j : ℕ => ((j:ℝ)+1) * (diff (sample T none u) j).re) := by
  let _ := hr.normalized
  have hi (k : ℕ) : Integrable (fun i => sample T (some i) u k) T.phaseMeasure :=
    (cont hr u k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (k : ℕ) : (∫ i, (sample T (some i) u k).re ∂T.phaseMeasure) = (sample T none u k).re := by
    refine (integral_re (hi k)).trans ?_
    exact congrArg Complex.re (hr.mixture (fun _ : Fin 2 => u) _ (separated_pair k))
  refine weighted_summable _ ?_ ?_ (mixture_positive h hr)
  · intro j
    rw [← he]
    exact integral_nonneg (fun i => (moments_first h i).1 j)
  · intro j
    rw [← he, ← he]
    exact integral_mono (hi (j+1)).re (hi j).re (fun i => (moments_first h i).2 j)

theorem Moments.little_o (h : Moments T u) (hr : T.Reconstructed) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * (diff (sample T none u) n).re) atTop (𝓝 0) := by
  let _ := hr.normalized
  have hi (k : ℕ) : Integrable (fun i => D T u i k) T.phaseMeasure :=
    (contD hr u k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine square_little_o _ (mixture_positive h hr) ?_ (h.summable hr)
  apply antitone_nat_of_succ_le
  intro j
  rw [← mixtureD hr, ← mixtureD hr]
  exact integral_mono (hi _) (hi _) (fun i => h.shape.decreasing i j)

end WilsonPair
