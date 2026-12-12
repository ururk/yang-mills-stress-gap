import Reality
import YangMills.Phases

/-! Joint moments of phase differences from unselected trains.
Each train has k clusters, with one of three separations in each cluster.
The continuum hierarchy is fixed before sending the intercluster spacing n
to infinity. All tokens are the same and no adjoint flags are required. -/
noncomputable section
namespace PhaseChoice

open YangMills YangMills.Wilson YangMills.Wilson.ObservablePhases
open WilsonPair Filter MeasureTheory
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {T : Hierarchy C} {lattice : WilsonData B C}

def pairWord (v : C.Token) (j : ℕ) : SeparatedWord C :=
  ⟨[(WilsonPair.pair j 0,v), (WilsonPair.pair j 1,v)], by
    have h := (show Function.Injective (WilsonPair.pair j).ofLp from separated_pair j).ne
      (show (0 : Fin 2) ≠ 1 by decide)
    simp [h]⟩

lemma pairWord_signature (i : T.Character) (v : C.Token) (j : ℕ) :
    signature T i (pairWord v j) = sample T (some i) (T.project v) j := by
  have he (t : Fin 2) : (pairWord v j).val.get t = (WilsonPair.pair j t, v) := by
    fin_cases t <;> rfl
  change T.correlation (some i)
    (fun t : Fin 2 => T.project ((pairWord v j).val.get t).2)
    (WithLp.toLp 2 (fun t : Fin 2 => ((pairWord v j).val.get t).1)) = _
  simp only [he]
  rfl

def coeff (d : Fin 3) : ℂ := if d = 1 then -2 else 1

def trainMoment (lattice : WilsonData B C) (T : Hierarchy C) (v : C.Token)
    (j k n : ℕ) : ℝ :=
  (∑ d : Fin k → Fin 3, (∏ a, coeff (d a)) * read T none
    (train lattice (fun a => pairWord v (j + (d a).val)) (fun _ => false) n)).re

private def summand (T : Hierarchy C) (j : ℕ) {k : ℕ} (d : Fin k → Fin 3)
    (i : T.Character) : ℂ :=
  (∏ a, coeff (d a)) * ∏ a, sample T (some i) (density T) (j + (d a).val)

private theorem expand (P : Reconstruction.Phases T) (j k : ℕ) (i : T.Character) :
    ((D T (density T) i j : ℝ) : ℂ)^k = ∑ d : Fin k → Fin 3, summand T j d i := by
  have hd : ((D T (density T) i j : ℝ) : ℂ) = diff (sample T (some i) (density T)) j :=
    Complex.ext rfl (phase_diff_real P i j).symm
  have he : diff (sample T (some i) (density T)) j =
      ∑ t : Fin 3, coeff t * sample T (some i) (density T) (j + t.val) := by
    simp [Fin.sum_univ_three, coeff, diff]
    ring
  rw [hd, he, Fintype.sum_pow]
  simp only [Finset.prod_mul_distrib, summand]

private theorem product_cont (hr : T.Reconstructed) (j : ℕ) {k : ℕ}
    (d : Fin k → Fin 3) :
    Continuous (fun i => ∏ a, sample T (some i) (density T) (j + (d a).val)) :=
  continuous_finsetProd _ (fun _ _ => cont hr _ _)

private theorem sum_integral (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (j k : ℕ) :
    ((∫ i, (D T (density T) i j)^k ∂T.phaseMeasure : ℝ) : ℂ) =
      ∑ d : Fin k → Fin 3, ∫ i, summand T j d i ∂T.phaseMeasure := by
  have := hr.normalized
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, expand P]
  exact integral_finsetSum _ fun d _ =>
    (continuous_const.mul (product_cont hr j d)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem train_term (law : ObservablePhases.Law lattice T)
    {v : C.Token} (hv : T.project v = density T) (j : ℕ) {k : ℕ} (d : Fin k → Fin 3) :
    Tendsto (fun n => (∏ a, coeff (d a)) * read T none
      (train lattice (fun a => pairWord v (j + (d a).val)) (fun _ => false) n))
      atTop (𝓝 (∫ i, summand T j d i ∂T.phaseMeasure)) := by
  have h := law.trains k (fun a => pairWord v (j + (d a).val)) (fun _ => false)
  simp only [Bool.false_eq_true, if_false, pairWord_signature, hv] at h
  unfold summand
  rw [integral_const_mul]
  exact h.const_mul _

/-- The real phase moment is obtained by a limit of unselected readings
on the same continuum hierarchy. The case k = 0 uses the empty train. -/
theorem train_moment (hr : T.Reconstructed) (P : Reconstruction.Phases T)
    (law : ObservablePhases.Law lattice T) {v : C.Token} (hv : T.project v = WilsonPair.density T)
    (j k : ℕ) : Tendsto (trainMoment lattice T v j k) atTop
      (𝓝 (∫ i, (WilsonPair.D T (WilsonPair.density T) i j)^k ∂T.phaseMeasure)) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin 3))
    (fun d _ => train_term law hv j d)
  rw [← sum_integral hr P] at h
  exact (Complex.continuous_re.tendsto _).comp h

end PhaseChoice
