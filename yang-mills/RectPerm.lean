import RectBase
import ThermalPaste

/-! Permutations of the four axes preserve the rectangular Wilson
partition function. Reversing the order of an oriented plaquette
inverts its parallel transport, preserving its real trace. -/
noncomputable section
namespace Rect
open YangMills (Axis GaugeGroup Directions timeAxis)
open MeasureTheory
open scoped WilsonCut
open scoped Classical Matrix.Norms.Frobenius

private def turn (π : Equiv.Perm Axis) (a : Directions) : Directions :=
  if h : π a.val.1 < π a.val.2 then ⟨(π a.val.1, π a.val.2), h⟩
  else ⟨(π a.val.2, π a.val.1), lt_of_le_of_ne (le_of_not_gt h)
    (π.injective.ne a.property.ne.symm)⟩

private lemma turn_bijective (π : Equiv.Perm Axis) : Function.Bijective (turn π) := by
  have inv (ρ : Equiv.Perm Axis) (a : Directions) : turn ρ.symm (turn ρ a) = a := by
    have ha := a.property
    unfold turn
    split <;> simp [ha,not_lt_of_ge ha.le]
  exact ⟨(show Function.LeftInverse (turn π.symm) (turn π) from inv π).injective,
    (show Function.RightInverse (turn π.symm) (turn π) from inv π.symm).surjective⟩

private def rot (l : Size) (π : Equiv.Perm Axis) : Site l ≃ Site (l ∘ π) :=
  (Equiv.piCongrLeft (fun a => ZMod (l a).val) π).symm

private lemma rot_step {l : Size} (π : Equiv.Perm Axis) (x : Site l) (a : Axis) :
    rot l π (x + Pi.single a 1) = rot l π x + Pi.single (π.symm a) 1 := by
  funext i
  simp only [rot,Equiv.piCongrLeft_symm_apply,Pi.add_apply]
  by_cases ha : π i = a
  · subst a
    simp
    have hp (a : Axis) (h : a = i) : (Pi.single a 1 : Site (l ∘ π)) i = 1 := by
      subst a
      simp
    exact (hp _ (π.symm_apply_apply i)).symm
  simp [ha, show i ≠ π.symm a by exact fun h => ha ((π.eq_symm_apply).mp h)]

variable {g : GaugeGroup} {l : Size}
private def liftLinks (π : Equiv.Perm Axis) (V : Configuration g (l ∘ π)) :
    Configuration g l := fun e => V (rot l π e.1, π.symm e.2)

private lemma rot_face (π : Equiv.Perm Axis) (V : Configuration g (l ∘ π)) (x : Site l)
    (a : Directions) :
    (plaquette (liftLinks π V) x a.val.1 a.val.2).val.val.trace.re =
      (plaquette V (rot l π x) (turn π.symm a).val.1 (turn π.symm a).val.2).val.val.trace.re := by
  have hinv (u : g.image) : (u⁻¹).val.val.trace.re = u.val.val.trace.re := by
    change (star u.val.val).trace.re = u.val.val.trace.re
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
    simp
  unfold turn
  split
  · simp only [plaquette,liftLinks,rot_step]
  rw [← hinv (plaquette (liftLinks π V) x a.val.1 a.val.2)]
  simp only [plaquette,liftLinks,rot_step,mul_inv_rev,inv_inv,mul_assoc]

private lemma rot_energy (π : Equiv.Perm Axis) (V : Configuration g (l ∘ π)) :
    wilsonEnergy (liftLinks π V) = wilsonEnergy V := by
  unfold wilsonEnergy
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Fintype.sum_equiv (rot l π) _ _ fun x => ?_
  exact Fintype.sum_bijective _ (turn_bijective π.symm) _ _ fun a => by
    rw [rot_face π V x a]

theorem normalizer_perm (μ : Measure g.image) [IsProbabilityMeasure μ]
    (l : Size) (β : ℝ) (π : Equiv.Perm Axis) :
    normalizer μ l β = normalizer μ (l ∘ π) β := by
  have hmp : MeasurePreserving (liftLinks (g := g) (l := l) π)
      (prior g (l ∘ π) μ) (prior g l μ) :=
    Thermal.pick_mp μ _ ((rot l π).prodCongr π.symm).injective
  let f := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  have hc : Continuous f :=
    (continuous_const.mul (continuous_energy g l)).rexp
  have hi := integral_map (μ := prior g (l ∘ π) μ) hmp.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hmp.map_eq] at hi
  simp only [f,rot_energy] at hi
  exact hi

end Rect
