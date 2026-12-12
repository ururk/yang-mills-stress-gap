import OrbitBase

/-! A bounded loss measured in the joint law. Its expectation bounds the
affinity deficit, and its square is controlled by twice that deficit. -/
noncomputable section
namespace Orbit
open MeasureTheory Slice

variable {X : Type} [MeasurableSpace X]

def loss (ν : Measure X) (v : X → X → ℝ) (x y : X) :=
  max 0 (1 - row ν v x * row ν v y / v x y)

def risk (ν : Measure X) (v : X → X → ℝ) :=
  ∫ x, ∫ y, (v x y)^2 * loss ν v x y ∂ν ∂ν

private def marginal (ν : Measure X) (v : X → X → ℝ) (z : X × X) :=
  row ν v z.1 * row ν v z.2

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    [TopologicalSpace.MetrizableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {v : X → X → ℝ}

private theorem marginal_cont (hv : State ν v) : Continuous (marginal ν v) :=
  ((row_cont hv).comp continuous_fst).mul ((row_cont hv).comp continuous_snd)

theorem loss_cont (hv : State ν v) : Continuous (Function.uncurry (loss ν v)) :=
  continuous_const.max (continuous_const.sub ((marginal_cont hv).div hv.cont
    (fun z => (hv.pos z.1 z.2).ne')))

omit [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    [IsProbabilityMeasure ν] in
theorem loss_bounds (hv : State ν v) (x y : X) :
    0 ≤ loss ν v x y ∧ loss ν v x y ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ ?_)⟩
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hv.pos x y).le

private theorem risk_eq (hv : State ν v) :
    risk ν v = ∫ z, v z.1 z.2 * max 0 (v z.1 z.2 - marginal ν v z) ∂ν.prod ν := by
  have hc : Continuous (fun z : X × X => v z.1 z.2 * max 0 (v z.1 z.2 - marginal ν v z)) :=
    hv.cont.mul (continuous_const.max (hv.cont.sub (marginal_cont hv)))
  rw [integral_prod _ (compact_int hc)]
  refine integral_congr_ae (ae_of_all _ fun x =>
    integral_congr_ae (ae_of_all _ fun y => ?_))
  simp only [loss, marginal, sq]
  rw [mul_assoc, mul_max_of_nonneg _ _ (hv.pos x y).le, mul_zero,
    mul_sub, mul_one, mul_div_cancel₀ _ (hv.pos x y).ne']

theorem risk_lower (hv : State ν v) : 1 - affinity ν v ≤ risk ν v := by
  rw [risk_eq hv, ← joint_norm hv, ← root_eq hv,
    ← integral_sub (compact_int (joint_cont hv)) (compact_int (root_cont hv))]
  refine integral_mono ((compact_int (joint_cont hv)).sub' (compact_int (root_cont hv)))
    (compact_int (hv.cont.mul (continuous_const.max (hv.cont.sub (marginal_cont hv))))) ?_
  intro z
  change (v z.1 z.2)^2 - v z.1 z.2 * row ν v z.1 * row ν v z.2 ≤ _
  rw [sq, mul_assoc (v z.1 z.2) (row ν v z.1), ← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hv.pos z.1 z.2).le

theorem risk_upper (hv : State ν v) : (risk ν v)^2 ≤ 2*(1 - affinity ν v) := by
  let V := Function.uncurry v
  let M := marginal ν v
  let K := fun z => max 0 (V z - M z)
  have hv' : Continuous V := hv.cont
  have hm : Continuous M := marginal_cont hv
  have hk : Continuous K := continuous_const.max (hv'.sub hm)
  have hvv : (∫ z, V z ^ 2 ∂ν.prod ν) = 1 := joint_norm hv
  have hmm : (∫ z, M z ^ 2 ∂ν.prod ν) = 1 := by
    simp only [M, marginal, mul_pow]
    rw [integral_prod_mul (fun x => (row ν v x)^2) (fun y => (row ν v y)^2),
      row_norm hv, one_mul]
  have hvm : (∫ z, V z * M z ∂ν.prod ν) = affinity ν v := by
    simp only [M, marginal, V, Function.uncurry, ← mul_assoc]
    exact root_eq hv
  have hi : Integrable (fun z => V z ^ 2) (ν.prod ν) := compact_int (hv'.pow 2)
  have hj : Integrable (fun z => 2 * (V z * M z)) (ν.prod ν) :=
    (compact_int (hv'.mul hm)).const_mul _
  have hl : Integrable (fun z => M z ^ 2) (ν.prod ν) := compact_int (hm.pow 2)
  rw [risk_eq hv]
  apply (integral_cs (ν.prod ν) hv' hk).trans
  rw [hvv, one_mul]
  calc
    _ ≤ ∫ z, V z^2 - 2*(V z*M z) + M z^2 ∂ν.prod ν := by
      refine integral_mono (compact_int (hk.pow 2)) ((hi.sub' hj).add hl) ?_
      intro z
      change (max 0 (V z - M z))^2 ≤ V z^2 - 2*(V z*M z) + M z^2
      rcases le_total 0 (V z - M z) with he | he
      · rw [max_eq_right he]
        exact le_of_eq (by ring)
      rw [max_eq_left he]
      nlinarith only [sq_nonneg (V z - M z)]
    _ = _ := by
      rw [integral_add (hi.sub' hj) hl, integral_sub hi hj, integral_const_mul, hvv, hvm, hmm]
      ring

end Orbit
