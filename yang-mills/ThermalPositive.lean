import ThermalWilson

/-! Positivity at arbitrary temporal lengths follows from the unmarked
strip integrand, independently of the length of the original torus. -/

noncomputable section
namespace WilsonStrip
open WilsonCut YangMills YangMills.Wilson Thermal MeasureTheory

private lemma positive_loop {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (w : Triple X)
    (hw : ∀ u, ((w u).re : ℂ) = w u) (hp : ∀ u, 0 < (w u).re) (H : ℕ) [NeZero H] :
    0 < partition μ (strip μ w 1) H := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let : IsProbabilityMeasure (arraysLaw (Fin H) μ) := by unfold arraysLaw; infer_instance
  let f (z : Arrays (Fin H) X) := ∏ i : Fin H,
    (w (z.2.1 i, z.1 i, z.2.2.1 i)).re * (w (z.2.1 i, z.1 (i+1), z.2.2.2 i)).re
  have hc : Continuous f := by unfold f; fun_prop
  have hf (z : Arrays (Fin H) X) : 0 < f z :=
    Finset.prod_pos fun _ _ => mul_pos (hp _) (hp _)
  have hi : 0 < ∫ z, f z ∂arraysLaw (Fin H) μ := by
    rw [integral_pos_iff_support_of_nonneg (fun z => (hf z).le)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp [Function.support, (hf _).ne']
  have he (x y t a b : X) : localFactor w 1 x y t a b =
      (((w (t,x,a)).re * (w (t,y,b)).re : ℝ) : ℂ) := by
    rw [localFactor, ContinuousMap.one_apply, mul_one, Complex.ofReal_mul,
      ← hw (t,x,a), Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re, hw (t,y,b)]
  rw [partition, empty_list, loop_integral μ w _ (by simp) (fun _ : Fin H => 1)
    (by intro i; simp)]
  simp_rw [he, ← Complex.ofReal_prod]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  exact hi

theorem positive_partition {g : GaugeGroup} (C : WilsonFamily g) (N p H : ℕ) (h : 0 < H) :
    0 < Thermal.partition (law C N p) (empty C N p) H := by
  let := C.probability
  let : NeZero H := ⟨h.ne'⟩
  exact positive_loop (law C N p) (halfWeight C N p) (fun _ => rfl)
    (fun _ => Real.exp_pos _) H

end WilsonStrip
