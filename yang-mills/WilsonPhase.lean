import WilsonPair
import PhaseDecay

/-!
One finite-lattice estimate implies a phase-by-phase ratio bound, given
positivity, monotonicity and log-convexity of the phase second differences.
These three hypotheses and the smearing estimate are treated in StressGap.md.
-/
noncomputable section
namespace WilsonPair
open YangMills YangMills.Wilson
open MeasureTheory Filter Set
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

def D (T : Hierarchy C) (u : T.Tag) (i : T.Character) (j : ℕ) : ℝ :=
  (diff (sample T (some i) u) j).re

lemma cont (h : T.Reconstructed) (u : T.Tag) (j : ℕ) :
    Continuous (fun i => sample T (some i) u j) :=
  h.characterContinuity (fun _ : Fin 2 => u) (pair j) (separated_pair j)

lemma contD (h : T.Reconstructed) (u : T.Tag) (j : ℕ) :
    Continuous (fun i => D T u i j) :=
  Complex.continuous_re.comp (((cont h u j).sub (cont h u (j+1))).sub
    ((cont h u (j+1)).sub (cont h u (j+2))))

theorem mixtureD (h : T.Reconstructed) (u : T.Tag) (j : ℕ) :
    (∫ i, D T u i j ∂T.phaseMeasure) = (diff (sample T none u) j).re := by
  let _ := h.normalized
  have hi (k : ℕ) : Integrable (fun i => sample T (some i) u k) T.phaseMeasure :=
    (cont h u k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (k : ℕ) : (∫ i, sample T (some i) u k ∂T.phaseMeasure) = sample T none u k :=
    h.mixture (fun _ : Fin 2 => u) (pair k) (separated_pair k)
  unfold D diff
  refine (integral_re (((hi j).sub (hi (j+1))).sub ((hi (j+1)).sub (hi (j+2))))).trans ?_
  rw [integral_sub' ((hi j).sub (hi (j+1))) ((hi (j+1)).sub (hi (j+2))),
      integral_sub' (hi j) (hi (j+1)), integral_sub' (hi (j+1)) (hi (j+2)), he, he, he]
  rfl

lemma Ordered.bound {f : ℕ → ℕ → ℂ} {z : ℂ} {r : ℝ} (h : Ordered f z)
    (hb : ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop, (f k N).re ≤ r) : z.re ≤ r := by
  obtain ⟨row, hrow, hz⟩ := h
  apply le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hz)
  filter_upwards [hrow, hb] with k hk hb'
  exact le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hk) hb'

/-- A condition solely on the finite Wilson integrals for the chosen token.
The lower bounds on k and N may depend on j, and that on N may depend on k. -/
def FiniteBound (C : WilsonFamily g) (o : ℕ → ℕ) (v : C.Token) (m K : ℝ) : Prop :=
  ∃ᶠ j : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    (diff (fun n => raw C v n (o k) N) j).re ≤ K * Real.exp (-m * (j : ℝ))

structure Shape (T : Hierarchy C) (u : T.Tag) : Prop where
  nonneg : ∀ i j, 0 ≤ D T u i j
  decreasing : ∀ i j, D T u i (j+1) ≤ D T u i j
  logconvex : ∀ i j, D T u i (j+1) ^ 2 ≤ D T u i j * D T u i (j+2)

theorem ratios (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} {u : T.Tag} (hv : T.project v = u)
    (hs : Shape T u) {m K : ℝ} (hw : FiniteBound C o v m K) :
    ∀ i j, D T u i (j+1) ≤ Real.exp (-m) * D T u i j := by
  let _ := hc.reconstruction.normalized
  let _ := hc.reconstruction.fullSupport
  apply PhaseDecay.phase_decay T.phaseMeasure (D T u) (contD hc.reconstruction u)
    hs.nonneg hs.decreasing hs.logconvex (C := K)
  apply hw.mono
  intro j hj
  rw [mixtureD hc.reconstruction, ← hv]
  have h := point hf ho hc v
  exact (((h j).sub (h (j+1))).sub ((h (j+1)).sub (h (j+2)))).bound hj

/-- For a normalized nonnegative smearing, the weighted spectral integral at
time j+1 is bounded by the point-pair difference. See §2 of StressGap.md. -/
def Dominated (μ : Measure Spacetime) (d : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, (∫ p in Spectral.positive,
    Real.exp (-((j+1 : ℕ) : ℝ) * time p) * (1 - Real.exp (-time p)) ^ 2 ∂μ) ≤ d j

lemma band_null_of_ratios {u : T.Tag} {m : ℝ} (i : T.Character)
    (hr : ∀ j, D T u i (j+1) ≤ Real.exp (-m) * D T u i j)
    (μ : Measure Spacetime) [IsFiniteMeasure μ] (hd : Dominated μ (D T u i)) :
    μ (Spectral.band m) = 0 := by
  have ub (j : ℕ) : D T u i j ≤ D T u i 0 * Real.exp (-m * (j : ℝ)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine (hr j).trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans ?_)
      rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add]
      exact le_of_eq (by ring)
  apply PhaseDecay.band_null_of_frequent_second_diff μ (C := D T u i 0 * Real.exp m)
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine (hd j).trans ((ub j).trans ?_)
  rw [mul_assoc, ← Real.exp_add, Nat.cast_succ, show m + -m * ((j : ℝ) + 1) = -m * j by ring]

theorem no_low_weight (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} {u : T.Tag} (hv : T.project v = u)
    (hs : Shape T u) {m K : ℝ} (hw : FiniteBound C o v m K)
    (i : T.Character) (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (hd : Dominated μ (D T u i)) :
    μ (Spectral.band m) = 0 := by
  exact band_null_of_ratios i (ratios hf ho hc hv hs hw i) μ hd

end WilsonPair
