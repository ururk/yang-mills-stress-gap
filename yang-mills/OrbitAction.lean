import OrbitBase

/-! A gauge transformation conjugates the plaquette holonomy at its base
vertex and preserves the product Haar probability on the links. -/
noncomputable section
namespace Orbit
open YangMills (Axis GaugeGroup)
open MeasureTheory
open scoped WilsonCut Matrix.Norms.Frobenius

theorem conjugate {G : Type} [Group G] (a b c d x y z w : G) :
    (a*x*b⁻¹)*((b*y*c⁻¹)*((d*z*c⁻¹)⁻¹*(a*w*d⁻¹)⁻¹)) = a*(x*(y*(z⁻¹*w⁻¹)))*a⁻¹ := by
  group

variable {g : GaugeGroup} {l : Rect.Size}

theorem plaquette (σ : Rect.Site l → g.image) (x : Rect.Configuration g l)
    (u : Rect.Site l) (i j : Axis) :
    Rect.plaquette (act σ x) u i j = σ u * Rect.plaquette x u i j * (σ u)⁻¹ := by
  simp only [Rect.plaquette, act, tip]
  rw [add_right_comm u (Pi.single j 1) (Pi.single i 1)]
  exact conjugate _ _ _ _ _ _ _ _

private theorem cyclic (a b : g.image) :
    (a * b).val.val.trace = (b * a).val.val.trace :=
  Matrix.trace_mul_comm a.val.val b.val.val

theorem energy (σ : Rect.Site l → g.image) (x : Rect.Configuration g l) :
    Rect.wilsonEnergy (act σ x) = Rect.wilsonEnergy x := by
  unfold Rect.wilsonEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [plaquette, cyclic, inv_mul_cancel_left]

theorem act_cont (σ : Rect.Site l → g.image) : Continuous (act σ) := by
  apply continuous_pi
  intro e
  exact (continuous_const.mul (continuous_apply e)).mul continuous_const

private theorem inverse_mp (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    MeasurePreserving Inv.inv μ μ := by
  have h : MeasurePreserving (Inv.inv ∘ Prod.fst) (μ.prod μ) μ :=
    measurePreserving_snd.comp (measurePreserving_mul_prod_inv μ μ)
  have hm := h.map_eq
  rw [← Measure.map_map measurable_inv measurable_fst,
    (measurePreserving_fst (μ := μ) (ν := μ)).map_eq] at hm
  exact ⟨measurable_inv, hm⟩

theorem act_mp (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (σ : Rect.Site l → g.image) :
    MeasurePreserving (act σ) (Rect.prior g l μ) (Rect.prior g l μ) := by
  have hi := inverse_mp μ
  have hr (a : g.image) : MeasurePreserving (fun x => x * a⁻¹) μ μ := by
    have hf := hi.comp ((measurePreserving_mul_left μ a).comp hi)
    simpa only [Function.comp_def, mul_inv_rev, inv_inv] using hf
  have ht (e : Rect.Edge l) :
      MeasurePreserving (fun x => σ e.1 * x * (σ (tip e))⁻¹) μ μ :=
    (hr (σ (tip e))).comp (measurePreserving_mul_left μ (σ e.1))
  exact measurePreserving_pi (fun _ => μ) (fun _ => μ) ht

end Orbit
