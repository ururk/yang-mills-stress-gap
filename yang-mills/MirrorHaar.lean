import RectAction
import CutSwap

/-! Site reflection on a rectangular torus. Haar invariance and the
two fixed slices yield a splitting of the unnormalized Wilson density.
The change of variables follows CutHaar. -/
noncomputable section
namespace Mirror
open YangMills (Axis GaugeGroup timeAxis)
open Rect MeasureTheory
open scoped Classical WilsonCut Matrix.Norms.Frobenius

variable {g : GaugeGroup} {l : Size}

private lemma permute_mp (μ : Measure g.image) [IsProbabilityMeasure μ]
    (π : Equiv.Perm (Site l × Axis)) :
    MeasurePreserving (fun U e => U (π e)) (prior g l μ) (prior g l μ) :=
  measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) π.symm (MeasurableEquiv.refl _)
    (fun _ => MeasurePreserving.id μ)

theorem translate_mp (μ : Measure g.image) [IsProbabilityMeasure μ] (b : Site l) :
    MeasurePreserving (fun U e => U (e.1 + b, e.2)) (prior g l μ) (prior g l μ) :=
  permute_mp μ ((Equiv.addRight b).prodCongr (Equiv.refl Axis))

/-- For a left-invariant probability law, the second marginal of
`(x,y) ↦ (y*x,x⁻¹)` is the original law. No commutativity is required. -/
private lemma inverse_mp (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    MeasurePreserving Inv.inv μ μ := by
  have h : MeasurePreserving (Inv.inv ∘ Prod.fst) (μ.prod μ) μ :=
    measurePreserving_snd.comp (measurePreserving_mul_prod_inv μ μ)
  have hm := h.map_eq
  rw [← Measure.map_map measurable_inv measurable_fst,
    (measurePreserving_fst (μ := μ) (ν := μ)).map_eq] at hm
  exact ⟨measurable_inv, hm⟩

theorem mirror_mp (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    MeasurePreserving timeMirrorLinks (prior g l μ) (prior g l μ) := by
  let τ : Equiv.Perm (Site l × Axis) :=
    ⟨mirror, mirror, mirror_involutive l, mirror_involutive l⟩
  let turn (e : Site l × Axis) (x : g.image) := if e.2 = timeAxis then x⁻¹ else x
  have ht (e : Site l × Axis) : MeasurePreserving (turn e) μ μ := by
    by_cases h : e.2 = timeAxis
    · simp only [turn, if_pos h]
      exact inverse_mp μ
    · simp only [turn, if_neg h]
      exact MeasurePreserving.id μ
  have he : timeMirrorLinks (g := g) (l := l) =
      fun U e => turn e (U (τ e)) := by
    funext U e
    change timeMirrorLinks U e = turn e (U (mirror e))
    by_cases h : e.2 = timeAxis <;> simp only [timeMirrorLinks, turn, mirror, h, if_true, if_false]
  rw [he]
  exact (measurePreserving_pi (fun _ => μ) (fun _ => μ) ht).comp (permute_mp μ τ)

theorem mirror_continuous (g : GaugeGroup) (l : Size) :
    Continuous (timeMirrorLinks (g := g) (l := l)) := by
  apply continuous_pi
  intro e
  by_cases h : e.2 = timeAxis
  · simp only [timeMirrorLinks, if_pos h]
    exact (continuous_apply _).inv
  · simp only [timeMirrorLinks, if_neg h]
    exact continuous_apply _

private theorem half_weight (hl : Even (l timeAxis).val) (e : Site l × Axis) :
    weight ((l timeAxis).val / 2) e =
      if pos (mirror e) then 0 else if pos e then 1 else 1/2 := by
  obtain ⟨x,a⟩ := e
  by_cases ha : a = timeAxis
  · subst a
    rw [if_congr (neg_time_iff hl x) rfl rfl]
    by_cases hx : (x timeAxis).val < (l timeAxis).val / 2
    · simp [weight, active, pos, hx, not_le_of_gt hx]
    simp [weight, active, hx, le_of_not_gt hx]
  rw [if_congr (neg_space_iff hl x ha) rfl rfl]
  simp only [weight, active, pos, ha, ne_eq, not_false_eq_true, and_true, or_false, true_and]
  split_ifs <;> first | rfl | omega

private theorem weight_add (hl : Even (l timeAxis).val) (e : Site l × Axis) :
    weight ((l timeAxis).val / 2) e + weight ((l timeAxis).val / 2) (mirror e) = 1 := by
  rw [half_weight hl, half_weight hl, mirror_involutive l e]
  by_cases hp : pos e
  · simp [hp, Rect.disjoint hl _ hp]
  by_cases hm : pos (mirror e) <;> norm_num [hp, hm]

theorem active_iff (hl : Even (l timeAxis).val) (e : Site l × Axis) :
    active ((l timeAxis).val / 2) e ↔ ¬ pos (mirror e) := by
  obtain ⟨x,a⟩ := e
  by_cases ha : a = timeAxis
  · subst a
    rw [neg_time_iff hl]
    simp [active]
  rw [neg_space_iff hl x ha]
  simp only [active, ha, ne_eq, not_false_eq_true, and_true]
  omega

theorem split_energy (hl : Even (l timeAxis).val) (U : Configuration g l) :
    wilsonEnergy U = energy ((l timeAxis).val / 2) U +
      energy ((l timeAxis).val / 2) (timeMirrorLinks U) := by
  rw [energy_reflect, energy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← add_mul, weight_add hl, one_mul]
  rfl

end Mirror
