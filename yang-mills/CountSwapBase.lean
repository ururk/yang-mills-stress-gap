import CountMoments

/-! Exchange the first spatial axis with the time axis on a Wilson cube.
When the axes of a face change order, the plaquette is inverted. -/
noncomputable section
namespace Count
open WilsonCut YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut Matrix.Norms.Frobenius

variable {g : GaugeGroup} {l : ℕ+} {C : WilsonFamily g} {B : Maxwell.Reference g}

def swapAxis : Equiv.Perm Axis := Equiv.swap (0:Axis) timeAxis

def swapSite (x : Site l) : Site l := fun i => x (swapAxis i)

def swapLinks (U : Configuration g l) : Configuration g l :=
  fun e => U (swapSite e.1,swapAxis e.2)

/-- Microscopic covariance of an ordered pair of tokens under an axis exchange. -/
def Symmetry (C : WilsonFamily g) (v w : C.Token) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ p x U,
    C.insertion N p v x (swapLinks U) = C.insertion N p w (swapSite x) U

theorem swap_twice (i : Axis) : swapAxis (swapAxis i) = i := by
  simp [swapAxis]

theorem swap_zero (l : ℕ+) : swapSite (0 : Site l) = 0 := rfl

theorem swap_add (x y : Site l) : swapSite (x+y) = swapSite x + swapSite y := rfl

theorem swap_single (i : Axis) (u : ZMod l.val) :
    swapSite (Pi.single i u : Site l) = Pi.single (swapAxis i) u := by
  funext j
  change (Pi.single i u : Site l) (swapAxis j) = _
  by_cases h : j = swapAxis i
  · subst j
    rw [swap_twice,Pi.single_eq_same,Pi.single_eq_same]
  have he : swapAxis j ≠ i := fun h' => h ((swap_twice j).symm.trans (congrArg swapAxis h'))
  rw [Pi.single_eq_of_ne he,Pi.single_eq_of_ne h]

private def permSites (l : ℕ+) : Equiv.Perm (Site l) :=
  let inv : Function.Involutive (swapSite (l:=l)) := fun x => by
    funext i
    change x (swapAxis (swapAxis i)) = _
    rw [swap_twice]
  ⟨swapSite,swapSite,inv,inv⟩

-- Specialize the change of orientation in RectPerm to this involution.
private def turn (a : Directions) : Directions :=
  if h : swapAxis a.val.1 < swapAxis a.val.2 then ⟨(swapAxis a.val.1,swapAxis a.val.2),h⟩
  else ⟨(swapAxis a.val.2,swapAxis a.val.1),lt_of_le_of_ne (le_of_not_gt h)
    (swapAxis.injective.ne a.property.ne.symm)⟩

private theorem turn_bijective : Function.Bijective turn := by
  have hi : Function.Involutive turn := by
    intro a
    have ha := a.property
    unfold turn
    split <;> simp [swap_twice,ha,not_lt_of_ge ha.le]
  exact hi.bijective

private theorem swap_face (U : Configuration g l) (x : Site l) (a : Directions) :
    (plaquette (swapLinks U) x a.val.1 a.val.2).val.val.trace.re =
    (plaquette U (swapSite x) (turn a).val.1 (turn a).val.2).val.val.trace.re := by
  have hinv (u : g.image) : (u⁻¹).val.val.trace.re = u.val.val.trace.re := by
    change (star u.val.val).trace.re = u.val.val.trace.re
    rw [Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose]
    simp
  unfold turn
  split
  · simp only [plaquette,swapLinks,swap_add,swap_single]
  rw [← hinv (plaquette (swapLinks U) x a.val.1 a.val.2)]
  simp only [plaquette,swapLinks,swap_add,swap_single,mul_inv_rev,inv_inv,mul_assoc]

theorem swap_energy (U : Configuration g l) : wilsonEnergy (swapLinks U) = wilsonEnergy U := by
  unfold wilsonEnergy
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Fintype.sum_equiv (permSites l) _ _ fun x => ?_
  exact Fintype.sum_bijective _ turn_bijective _ _ fun a => by rw [swap_face]; rfl

theorem swap_integral (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)
    (F : Configuration g l → ℂ) (hf : Continuous F) :
    (∫ U, F U ∂wilsonLaw g l β μ) = ∫ U, F (swapLinks U) ∂wilsonLaw g l β μ := by
  have hm : MeasurePreserving swapLinks (prior g l μ) (prior g l μ) :=
    Thermal.pick_mp μ _ ((permSites l).prodCongr swapAxis).injective
  have hc : Continuous (fun U : Configuration g l =>
      (Real.exp (-β * wilsonEnergy U) : ℂ) * F U) :=
    (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_energy g l)).rexp).mul hf
  have he := integral_map (μ := prior g l μ) hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at he
  simp only [swap_energy] at he
  rw [wilson_integral,wilson_integral]
  exact congrArg (fun z : ℂ => z / _) he

theorem swapped_pair (L : WilsonData B C) {v w : C.Token} (hs : Symmetry C v w) :
    ∀ᶠ N in atTop, ∀ p (x : Site (C.period p * C.denominator N)),
      C.finiteMoment N p (fun _ : Fin 2 => v) (fun i => if i = 0 then 0 else x) =
      C.finiteMoment N p (fun _ : Fin 2 => w) (fun i => if i = 0 then 0 else swapSite x) := by
  let _ := C.probability
  filter_upwards [hs] with N hn p x
  unfold WilsonFamily.finiteMoment
  simp only [Fin.prod_univ_two,if_true,if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  refine (swap_integral C.haar (C.beta N p)
    (fun U => C.insertion N p v 0 U * C.insertion N p v x U)
    ((L.regular.continuous N p v 0).mul (L.regular.continuous N p v x))).trans ?_
  simp only [hn,swap_zero]

end Count
