import SlicePressure

/-! The relative entropy of the joint density against the reference
product measure splits into mutual information and the two equal
one-section relative entropies. -/
noncomputable section
namespace Balance
open MeasureTheory Slice

variable {X : Type} [MeasurableSpace X]

def marginalKL (μ : Measure X) (v : X → X → ℝ) :=
  ∫ x, (row μ v x)^2 * Real.log ((row μ v x)^2) ∂μ

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {v : X → X → ℝ}

theorem marginal_nonneg (hv : State μ v) : 0 ≤ marginalKL μ v := by
  have hr := (row_cont hv).pow 2
  have hl := hr.log (fun x => (pow_pos (row_pos hv x) 2).ne')
  have hi : Integrable (fun x => (row μ v x)^2) μ := compact_int hr
  calc
    0 = ∫ x, (row μ v x)^2 - 1 ∂μ := by
      rw [integral_sub hi (integrable_const _), row_norm hv, integral_const,
        probReal_univ, one_smul, sub_self]
    _ ≤ marginalKL μ v := integral_mono (hi.sub' (integrable_const _))
      (compact_int (hr.mul hl)) fun x => Real.self_sub_one_le_mul_log (sq_nonneg _)

theorem pair_eq (hv : State μ v) :
    (∫ z, joint v z * Real.log (joint v z) ∂μ.prod μ) = info μ v + 2 * marginalKL μ v := by
  let L (x : X) := Real.log ((row μ v x)^2)
  have hl : Continuous L :=
    ((row_cont hv).pow 2).log fun x => (pow_pos (row_pos hv x) 2).ne'
  have hi : Integrable (fun z => joint v z * contrast μ v z) (μ.prod μ) :=
    compact_int ((joint_cont hv).mul (contrast_cont hv))
  have hx : Integrable (fun z => joint v z * L z.1) (μ.prod μ) :=
    compact_int ((joint_cont hv).mul (hl.comp continuous_fst))
  have hy : Integrable (fun z => joint v z * L z.2) (μ.prod μ) :=
    compact_int ((joint_cont hv).mul (hl.comp continuous_snd))
  have ex : (∫ z, joint v z * L z.1 ∂μ.prod μ) = marginalKL μ v := by
    rw [integral_prod _ hx]
    refine integral_congr_ae (ae_of_all μ fun x => ?_)
    change (∫ y, joint v (x,y) * L x ∂μ) = (row μ v x)^2 * L x
    have h : (∫ y, joint v (x,y) ∂μ) = (row μ v x)^2 := (row_sq hv x).symm
    rw [integral_mul_const, h]
  have ey : (∫ z, joint v z * L z.2 ∂μ.prod μ) = marginalKL μ v := by
    rw [integral_prod_symm _ hy]
    refine integral_congr_ae (ae_of_all μ fun y => ?_)
    have h : (∫ x, joint v (x,y) ∂μ) = (row μ v y)^2 := by
      rw [row_sq hv y]
      exact integral_congr_ae (ae_of_all μ fun x => congrArg (· ^ 2) (hv.symm x y))
    change (∫ x, joint v (x,y) * L y ∂μ) = (row μ v y)^2 * L y
    rw [integral_mul_const, h]
  calc
    _ = (∫ z, joint v z * contrast μ v z ∂μ.prod μ) +
        (∫ z, joint v z * L z.1 ∂μ.prod μ) + (∫ z, joint v z * L z.2 ∂μ.prod μ) := by
      have hix : Integrable (fun z => joint v z * contrast μ v z + joint v z * L z.1)
          (μ.prod μ) := hi.add hx
      rw [← integral_add hi hx, ← integral_add hix hy]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [contrast, L]
      ring
    _ = _ := by rw [ex, ey, info, two_mul, add_assoc]

end Balance
