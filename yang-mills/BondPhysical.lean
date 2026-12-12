import BondDensity
import SliceTerminal

/-! The difference between a direct and a crossed measurement on two
independent Wilson configurations tests the joint density of the two
sections against the product of its marginals. -/
noncomputable section
namespace Bond
open MeasureTheory Slice
open YangMills (GaugeGroup)
open scoped WilsonCut

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace.MetrizableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {v : X → X → ℝ}

private theorem second (hv : State ν v) {f : X → ℝ} (hc : Continuous f) :
    (∫ x, ∫ y, (v x y)^2 * f y ∂ν ∂ν) = ∫ y, (row ν v y)^2 * f y ∂ν := by
  have hi : Integrable (fun z : X × X => (v z.1 z.2)^2 * f z.2) (ν.prod ν) :=
    compact_int ((hv.cont.pow 2).mul (hc.comp continuous_snd))
  rw [← integral_prod _ hi, integral_prod_symm _ hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (∫ x, (v x y)^2 * f y ∂ν) = (row ν v y)^2 * f y
  rw [integral_mul_const, row_sq hv]
  exact congrArg (· * f y) (integral_congr_ae (ae_of_all _ fun x =>
    congrArg (· ^ 2) (hv.symm x y)))

omit [CompactSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]
    [IsProbabilityMeasure ν] in
private theorem first (hv : State ν v) (f : X → ℝ) :
    (∫ x, ∫ y, (v x y)^2 * f x ∂ν ∂ν) = ∫ x, (row ν v x)^2 * f x ∂ν := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (∫ y, (v x y)^2 * f x ∂ν) = (row ν v x)^2 * f x
  rw [integral_mul_const, row_sq hv]

private theorem subtract (hv : State ν v) {f : X → X → ℝ}
    (hc : Continuous (Function.uncurry f)) :
    (∫ x, ∫ y, ((v x y)^2 - (row ν v x * row ν v y)^2) * f x y ∂ν ∂ν) =
      (∫ x, ∫ y, (v x y)^2 * f x y ∂ν ∂ν) -
      ∫ x, (row ν v x)^2 * (∫ y, (row ν v y)^2 * f x y ∂ν) ∂ν := by
  let R := fun x => (row ν v x)^2
  let G := fun x => ∫ y, R y * f x y ∂ν
  have hr : Continuous R := (row_cont hv).pow 2
  have hg : Continuous G := integral_cont ν (f := fun x y => R y * f x y)
    ((hr.comp continuous_snd).mul hc)
  have hj := integral_cont ν (f := fun x y => (v x y)^2 * f x y) (by
    simp only [sq]
    exact (hv.cont.mul hv.cont).mul hc)
  have hh : Integrable (fun x => (row ν v x)^2 * (∫ y, (row ν v y)^2 * f x y ∂ν)) ν :=
    compact_int (hr.mul hg)
  rw [← integral_sub (compact_int hj) hh]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hf : Continuous (f x) := hc.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun y => (v x y)^2 * f x y) ν :=
    compact_int (((section_cont hv x).pow 2).mul hf)
  have hk : Integrable (fun y => R x * (R y * f x y)) ν :=
    (compact_int (hr.mul hf)).const_mul _
  change _ = (∫ y, (v x y)^2 * f x y ∂ν) - R x * (∫ y, R y * f x y ∂ν)
  rw [← integral_const_mul, ← integral_sub hi hk]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [R, mul_pow, sub_mul, mul_assoc]

end

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) (h : ℕ+) (i : Fin 4)
    {f : Rect.Configuration g (shape h i) → Rect.Configuration g (shape h i) → ℝ}

theorem physical (hc : Continuous (Function.uncurry f)) (hl : Local h f) :
    let ν := prior μ h i
    let v := amplitude μ β h i
    (∫ z : Twins g (shape h i), density β z * (direct h f z - crossed h f z) ∂ν.prod ν) =
      (Rect.normalizer μ (shape h i) β)^2 *
      ∫ x, ∫ y, ((v x y)^2 - (row ν v x * row ν v y)^2) * f x y ∂ν ∂ν := by
  intro ν v
  let X := Rect.Configuration g (shape h i)
  let Z := Rect.normalizer μ (shape h i) β
  let W := fun U : X => Real.exp (-β * Rect.wilsonEnergy U)
  let a := Rect.view (g:=g) (l:=shape h i) h.val (1:Fin 2)
  let b := Rect.view (g:=g) (l:=shape h i) h.val (0:Fin 2)
  let R := fun x => (row ν v x)^2
  let G := fun x => ∫ y, R y * f x y ∂ν
  have hv : State ν v := state μ β h i
  have hZ : 0 < Z := Rect.positive μ β _
  have hj (F : X → X → ℝ) (hF : Continuous (Function.uncurry F)) (hL : Local h F) :
      (∫ U, W U * F (a U) (b U) ∂ν) = Z * ∫ x, ∫ y, (v x y)^2 * F x y ∂ν ∂ν := by
    rw [mul_comm Z]
    exact ((eq_div_iff hZ.ne').mp (physical_joint μ β h (shape_time h i) hF hL)).symm
  have hr : Continuous R := (row_cont hv).pow 2
  have hg : Continuous G := integral_cont ν (f := fun x y => R y * f x y)
    ((hr.comp continuous_snd).mul hc)
  have hfar : (∫ U, W U * G (a U) ∂ν) = Z * ∫ x, R x * G x ∂ν := by
    have he := hj (fun x _ => G x) (hg.comp continuous_fst) (by
      intro x x' y y' hx _
      exact integral_congr_ae (ae_of_all _ fun z =>
        congrArg (R z * ·) (hl x x' z z hx (fun _ _ => rfl))))
    exact he.trans (congrArg (Z * ·) (first hv G))
  have hnear (x : X) : (∫ U, W U * f x (b U) ∂ν) = Z * G x := by
    have hf : Continuous (f x) := hc.comp (continuous_const.prodMk continuous_id)
    have he := hj (fun _ y => f x y) (hf.comp continuous_snd) (by
      intro _ _ y y' _ hy
      exact hl x x y y' (fun _ _ => rfl) hy)
    exact he.trans (congrArg (Z * ·) (second hv hf))
  have hd : Integrable (fun z => density β z * direct h f z) (ν.prod ν) :=
    compact_int ((density_cont g _ β).mul (direct_cont h hc))
  have ht : Integrable (fun z => density β z * crossed h f z) (ν.prod ν) :=
    compact_int ((density_cont g _ β).mul (crossed_cont h hc))
  have h1 : (∫ z, density β z * direct h f z ∂ν.prod ν) =
      Z^2 * (∫ x, ∫ y, (v x y)^2 * f x y ∂ν ∂ν) := by
    calc
      _ = ∫ z : X × X, (W z.1 * f (a z.1) (b z.1)) * W z.2 ∂ν.prod ν := by
        exact integral_congr_ae (ae_of_all _ fun z => mul_right_comm _ _ _)
      _ = _ := by
        rw [integral_prod_mul (fun U => W U * f (a U) (b U)) W, hj f hc hl]
        rw [show (∫ U, W U ∂ν) = Z from rfl]
        ring
  have h2 : (∫ z, density β z * crossed h f z ∂ν.prod ν) =
      Z^2 * (∫ x, R x * G x ∂ν) := by
    rw [integral_prod_symm _ ht]
    calc
      _ = ∫ V, Z * (W V * G (a V)) ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun V => ?_)
        change (∫ U, W U * W V * f (a V) (b U) ∂ν) = Z * (W V * G (a V))
        rw [mul_left_comm Z, ← hnear, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun U => by dsimp; ring)
      _ = _ := by rw [integral_const_mul, hfar, sq, mul_assoc]
  simp only [mul_sub]
  rw [integral_sub hd ht,h1,h2,← mul_sub, subtract hv hc]

end Bond
