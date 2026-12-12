import Mathlib
import YangMills.Geometry

/-! Finite-dimensional approximation of a moving Hilbert vector.
The countable dense set is in the parameter space. The Hilbert space
itself need not be separable. -/
noncomputable section
namespace StressGap

open YangMills MeasureTheory Filter Set TopologicalSpace
open scoped Topology InnerProductSpace

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

def approxSpace (Y : ℝ × Space → E) (n : ℕ) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun i : Fin n => Y (denseSeq (ℝ × Space) i.val))

instance approxSpace_finite (Y : ℝ × Space → E) (n : ℕ) :
    FiniteDimensional ℂ (approxSpace Y n) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- The increasing finite span of sample values suffices at every parameter. -/
theorem finite_approx {Y : ℝ × Space → E} (hy : Continuous Y) (y : ℝ × Space) :
    Tendsto (fun n => (approxSpace Y n).starProjection (Y y)) atTop (𝓝 (Y y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hyc := mem_closure_image hy.continuousAt (denseRange_denseSeq (ℝ × Space) y)
  obtain ⟨_, ⟨_, ⟨i,rfl⟩,rfl⟩, hi⟩ := Metric.mem_closure_iff.mp hyc ε hε
  filter_upwards [eventually_gt_atTop i] with n hn
  have hv : Y (denseSeq (ℝ × Space) i) ∈ approxSpace Y n :=
    Submodule.subset_span ⟨⟨i,hn⟩,rfl⟩
  rw [dist_comm, dist_eq_norm, Submodule.starProjection_minimal]
  rw [dist_eq_norm] at hi
  exact lt_of_le_of_lt (ciInf_le (show BddBelow
    (Set.range (fun v : approxSpace Y n => ‖Y y - v.val‖)) from
      ⟨0, by rintro _ ⟨v,rfl⟩; exact norm_nonneg _⟩) ⟨_,hv⟩) hi

private lemma finite_integral {Y : ℝ × Space → E}
    (φ : ℝ × Space → ℂ) (hi : Integrable (fun y => φ y • Y y))
    (U : ℝ × Space → E →L[ℂ] G) (hu : ∀ v, Continuous (fun y => U y v))
    {C : ℝ} (hb : ∀ y, ‖U y‖ ≤ C)
    (hz : ∀ e v : E, (∫ y, (φ y * inner ℂ e (Y y)) • U y v) = 0)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] :
    Integrable (fun y => φ y • U y (V.starProjection (Y y))) ∧
      (∫ y, φ y • U y (V.starProjection (Y y))) = 0 := by
  let b := stdOrthonormalBasis ℂ V
  let term (i : Fin (Module.finrank ℂ V)) (y : ℝ × Space) :=
    (φ y * inner ℂ (b i).val (Y y)) • U y (b i).val
  have ht (i) : Integrable (term i) := by
    have ha : Integrable (fun y => φ y * inner ℂ (b i).val (Y y)) := by
      simpa only [Function.comp_def, map_smul, smul_eq_mul, innerSL_apply_apply]
        using (innerSL ℂ (b i).val).integrable_comp hi
    exact ha.smul_bdd (C * ‖(b i).val‖) (hu _).aestronglyMeasurable (ae_of_all _ fun y =>
      ((U y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)))
  have he : (fun y => φ y • U y (V.starProjection (Y y))) = fun y => ∑ i, term i y := by
    funext y
    rw [b.starProjection_eq_sum_rankOne]
    simp only [_root_.sum_apply, InnerProductSpace.rankOne_apply, map_sum,
      map_smul, Finset.smul_sum, smul_smul, term]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => ht i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => ht i)]
  exact Finset.sum_eq_zero fun i _ => hz _ _

/-- Lift scalar coefficient identities to a variable vector acted on by a
uniformly bounded strongly continuous family. -/
theorem finite_lift {Y : ℝ × Space → E} (hy : Continuous Y)
    (φ : ℝ × Space → ℂ) (hi : Integrable (fun y => φ y • Y y))
    (U : ℝ × Space → E →L[ℂ] G) (hu : ∀ v, Continuous (fun y => U y v))
    (hb : ∃ C : ℝ, ∀ y, ‖U y‖ ≤ C)
    (hz : ∀ e v : E, (∫ y, (φ y * inner ℂ e (Y y)) • U y v) = 0) :
    (∫ y, φ y • U y (Y y)) = 0 := by
  obtain ⟨C, hc⟩ := hb
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  let F (n : ℕ) (y : ℝ × Space) := φ y • U y ((approxSpace Y n).starProjection (Y y))
  have hf (n : ℕ) : Integrable (F n) ∧ (∫ y, F n y) = 0 :=
    finite_integral φ hi U hu hc hz (approxSpace Y n)
  have hbnd (n : ℕ) (y : ℝ × Space) : ‖F n y‖ ≤ C * ‖φ y • Y y‖ := by
    unfold F
    rw [norm_smul, norm_smul, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (((U y).le_opNorm _).trans
      (mul_le_mul (hc y) ((approxSpace Y n).norm_starProjection_apply_le _)
        (norm_nonneg _) hC)) (norm_nonneg _)
  have ht : Tendsto (fun n => ∫ y, F n y) atTop (𝓝 (∫ y, φ y • U y (Y y))) := by
    apply tendsto_integral_of_dominated_convergence (fun y => C * ‖φ y • Y y‖)
      (fun n => (hf n).1.aestronglyMeasurable) (hi.norm.const_mul C)
      (fun n => ae_of_all _ (hbnd n))
    exact ae_of_all _ fun y => tendsto_const_nhds.smul
      (((U y).continuous.tendsto _).comp (finite_approx hy y))
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (hf n).2.symm))

end StressGap
