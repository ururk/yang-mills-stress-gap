import ChessBase

/-! Axis permutations act on both oriented faces and all corner bits.
The link and orientation changes below follow RectPerm. -/
noncomputable section
namespace Chess
open Rect MeasureTheory
open YangMills (Axis GaugeGroup Directions)
open scoped Classical WilsonCut Matrix.Norms.Frobenius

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

private def reindex (π : Equiv.Perm Axis) : Equiv.Perm Bits :=
  Equiv.arrowCongr π.symm (Equiv.refl Bool)

private lemma corner_rot (π : Equiv.Perm Axis) (x : Site l) (a : Directions) (b : Bits) :
    rot l π (x + corner l a b) =
      rot l π x + corner (l ∘ π) (turn π.symm a) (reindex π b) := by
  funext i
  have ha : (i = (turn π.symm a).val.1 ∨ i = (turn π.symm a).val.2) ↔
      (π i = a.val.1 ∨ π i = a.val.2) := by
    unfold turn
    split
    · exact or_congr π.eq_symm_apply π.eq_symm_apply
    · exact (or_congr π.eq_symm_apply π.eq_symm_apply).trans or_comm
  have hb : (reindex π b) i = b (π i) := rfl
  simp only [rot,Equiv.piCongrLeft_symm_apply,Pi.add_apply,corner,hb,ha]

private lemma cell_rot (π : Equiv.Perm Axis) (V : Configuration g (l ∘ π)) (x : Site l) :
    cell x (liftLinks π V) = cell (rot l π x) V := by
  unfold cell
  refine Fintype.sum_bijective _ (turn_bijective π.symm) _ _ fun a => ?_
  refine Fintype.sum_equiv (reindex π) _ _ fun b => ?_
  simp only [Seam.observable, face, rot_face π V _ a, corner_rot]

private lemma bill_rot (π : Equiv.Perm Axis) (V : Configuration g (l ∘ π)) (s : Pattern l) :
    bill s (liftLinks π V) = bill (spin π s) V := by
  unfold bill
  refine Fintype.sum_equiv (rot l π) _ _ fun x => ?_
  simp only [spin, Function.comp_apply, Equiv.symm_apply_apply, cell_rot]

private lemma cont_bill (g : GaugeGroup) (s : Pattern l) :
    Continuous (bill (g:=g) s) := by
  refine continuous_finsetSum _ fun x _ => ?_
  split
  · exact continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun b _ => Seam.observable_cont g (x + corner l a b,a)
  · exact continuous_const

theorem tilted_spin (μ : Measure g.image) [IsProbabilityMeasure μ] (β t : ℝ)
    (π : Equiv.Perm Axis) (s : Pattern l) : tilted μ β t (spin π s) = tilted μ β t s := by
  have hmp : MeasurePreserving (liftLinks (g := g) (l := l) π)
      (prior g (l ∘ π) μ) (prior g l μ) :=
    Thermal.pick_mp μ _ ((rot l π).prodCongr π.symm).injective
  let f := fun U : Configuration g l =>
    Real.exp (-β * wilsonEnergy U) * Real.exp (t * bill s U)
  have hc : Continuous f := ((continuous_const.mul (continuous_energy g l)).rexp).mul
    (continuous_const.mul (cont_bill g s)).rexp
  have hi := integral_map (μ:=prior g (l ∘ π) μ) hmp.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hmp.map_eq] at hi
  simp only [f, rot_energy, bill_rot] at hi
  exact hi.symm

private lemma rot_reverse (π : Equiv.Perm Axis) (a : Axis) (x : Site l) :
    reverse (π.symm a) (rot l π x) = rot l π (reverse a x) := by
  funext i
  by_cases ha : π i = a
  · subst a
    rw [π.symm_apply_apply]
    simp [reverse, rot]
  have hi : i ≠ π.symm a := fun h => ha (π.eq_symm_apply.mp h)
  simp [reverse, rot, hi, ha]

theorem spin_copy (π : Equiv.Perm Axis) (a : Axis) (b : Bool) (s : Pattern l) :
    spin π (copy a b s) = copy (π.symm a) b (spin π s) := by
  funext y
  obtain ⟨x,rfl⟩ := (rot l π).surjective y
  have hs : side (π.symm a) (rot l π x) ↔ side a x := by
    have ht (i : Axis) : side i (rot l π x) ↔ side (π i) x := by
      simp only [side, rot, Equiv.piCongrLeft_symm_apply, Function.comp_apply]
    rw [ht, π.apply_symm_apply]
  simp only [spin, Function.comp_apply, copy, rot_reverse, Equiv.symm_apply_apply, hs]

end Chess
