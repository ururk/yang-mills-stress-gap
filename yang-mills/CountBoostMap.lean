import Mathlib
import YangMills.Wightman

/-! The boost in the plane of the first and last axes, parametrized
by its off-diagonal entry. -/
noncomputable section
namespace Count
open YangMills

def gamma (s : ℝ) := Real.sqrt (1+s^2)

theorem gamma_sq (s : ℝ) : gamma s ^ 2 = 1+s^2 :=
  Real.sq_sqrt (by positivity)

theorem gamma_pos (s : ℝ) : 0 < gamma s := by unfold gamma; positivity

@[simp] theorem gamma_zero : gamma 0 = 1 := by simp [gamma]

@[simp] theorem gamma_neg (s : ℝ) : gamma (-s) = gamma s := by simp [gamma]

private def elem (i j : Axis) : Spacetime →L[ℝ] Spacetime :=
  (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i 1)

def planeMap (s : ℝ) : Spacetime →L[ℝ] Spacetime :=
  1 + (gamma s - 1) • (elem 0 0 + elem 3 3) + s • (elem 0 3 + elem 3 0)

private theorem elem_at (i j : Axis) (x : Spacetime) (k : Axis) :
    elem i j x k = if i = k then x j else 0 := by
  change (x j • EuclideanSpace.single i (1:ℝ)) k = _
  by_cases h : i = k
  · subst k; simp
  simp [h,Ne.symm h]

private theorem plane_zero (s : ℝ) (x : Spacetime) :
    planeMap s x 0 = gamma s * x 0 + s * x 3 := by
  simp [planeMap,elem_at]
  ring

private theorem plane_one (s : ℝ) (x : Spacetime) :
    planeMap s x 1 = x 1 := by simp [planeMap,elem_at]

private theorem plane_two (s : ℝ) (x : Spacetime) :
    planeMap s x 2 = x 2 := by simp [planeMap,elem_at]

private theorem plane_three (s : ℝ) (x : Spacetime) :
    planeMap s x 3 = gamma s * x 3 + s * x 0 := by
  simp [planeMap,elem_at]
  ring

theorem plane_start : planeMap 0 = 1 := by ext1 x; simp [planeMap]

private theorem plane_cancel (s : ℝ) (x : Spacetime) :
    planeMap (-s) (planeMap s x) = x := by
  ext i
  fin_cases i
  · change planeMap (-s) (planeMap s x) 0 = x 0
    rw [plane_zero,plane_zero,plane_three,gamma_neg]
    linear_combination (x 0) * gamma_sq s
  · exact (plane_one _ _).trans (plane_one _ _)
  · exact (plane_two _ _).trans (plane_two _ _)
  · change planeMap (-s) (planeMap s x) 3 = x 3
    rw [plane_three,plane_three,plane_zero,gamma_neg]
    linear_combination (x 3) * gamma_sq s

private theorem space_sq (x : Spacetime) :
    ‖spatial x‖^2 = (x 0)^2+(x 1)^2+(x 2)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  rfl

private theorem mink (s : ℝ) (x : Spacetime) :
    minkowskiSquare (planeMap s x) = minkowskiSquare x := by
  unfold minkowskiSquare
  rw [space_sq,space_sq]
  change (planeMap s x 3)^2 - _ = (x 3)^2 - _
  rw [plane_zero,plane_one,plane_two,plane_three]
  linear_combination ((x 3)^2-(x 0)^2) * gamma_sq s

private theorem stays (s : ℝ) (x : Spacetime) (h : x ∈ forwardCone) :
    planeMap s x ∈ forwardCone := by
  change ‖spatial x‖ ≤ time x at h
  have hx : |x 0| ≤ time x := by
    refine le_trans ?_ h
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs,space_sq]
    linarith only [sq_nonneg (x 1),sq_nonneg (x 2)]
  have hs : |s| ≤ gamma s := by
    apply le_of_sq_le_sq _ (gamma_pos _).le
    rw [sq_abs,gamma_sq]
    linarith
  have hpos : 0 ≤ time (planeMap s x) := by
    have hle : |s * x 0| ≤ gamma s * time x := by
      rw [abs_mul]
      exact mul_le_mul hs hx (abs_nonneg _) (gamma_pos _).le
    change 0 ≤ planeMap s x 3
    rw [plane_three]
    change |s * x 0| ≤ gamma s * x 3 at hle
    linarith only [(abs_le.mp hle).1]
  apply le_of_sq_le_sq _ hpos
  have he := mink s x
  unfold minkowskiSquare at he
  linarith only [he,pow_le_pow_left₀ (norm_nonneg _) h 2]

private theorem det_four (s : ℝ) :
    LinearMap.det (planeMap s).toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun Axis ℝ).toBasis
  let P := LinearMap.toMatrix b b (planeMap s).toLinearMap
  have he (i j : Axis) : P i j = planeMap s (EuclideanSpace.single j 1) i := by
    rw [show P i j = _ from LinearMap.toMatrix_apply b b (planeMap s).toLinearMap i j]
    simp only [b,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,ContinuousLinearMap.coe_coe]
  rw [← LinearMap.det_toMatrix b]
  change Matrix.det P = _
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,Matrix.submatrix_apply,he,plane_zero,plane_one,plane_two,plane_three,
    Fin.succAbove]
  linear_combination gamma_sq s

private def planeUnit (s : ℝ) : (Spacetime →L[ℝ] Spacetime)ˣ where
  val := planeMap s
  inv := planeMap (-s)
  val_inv := by
    ext1 x
    change planeMap s (planeMap (-s) x) = x
    simpa only [neg_neg] using plane_cancel (-s) x
  inv_val := by ext1 x; exact plane_cancel s x

def boost (s : ℝ) : ProperLorentz :=
  ⟨planeUnit s,det_four s,mink s,fun x => ⟨fun h => by
    have hi := stays (-s) (planeMap s x) h
    rwa [plane_cancel] at hi,stays s x⟩⟩

theorem boost_start : (boost 0).val = 1 := Units.ext plane_start

theorem boost_cont : Continuous boost := by
  have hp : Continuous planeMap := by unfold planeMap gamma; fun_prop
  have hu : Continuous planeUnit :=
    Units.continuous_iff.mpr ⟨hp,show Continuous (fun s : ℝ => planeMap (-s)) from hp.comp
      continuous_neg⟩
  exact hu.subtype_mk _

theorem plane_delta (s a : ℝ) :
    (boost s).val.val (EuclideanSpace.single 0 a) - EuclideanSpace.single 0 a =
      (a * (gamma s - 1)) • (EuclideanSpace.single 0 (1 : ℝ) : Spacetime) +
      EuclideanSpace.single timeAxis (s*a) := by
  change planeMap s _ - _ = _
  rw [show timeAxis = 3 by decide]
  ext i
  have hall : ∀ i : Axis, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hall i with rfl|rfl|rfl|rfl <;>
    simp [plane_zero,plane_one,plane_two,plane_three]; ring

end Count
