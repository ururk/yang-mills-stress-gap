import SeamTilt

/-! When two changes of boundary conditions have additive effects on
the action, the mixed free energy is an interior covariance. -/
noncomputable section
namespace Slice
open MeasureTheory

variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (β : ℝ)

def free (H : Y → ℝ) := Real.log (∫ x, Real.exp (-β * H x) ∂μ)

variable [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] [IsProbabilityMeasure μ]

theorem response {H F G L : Y → ℝ} (hh : Continuous H) (hf : Continuous F)
    (hg : Continuous G) (hs : ∀ x, L x + H x = F x + G x) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ t ∈ Set.Ioo (0:ℝ) 1,
      free μ β H + free μ β L - free μ β F - free μ β G =
        Seam.mixed μ (fun x => Real.exp (-β * H x))
          (fun x => β*(H x - F x)) (fun x => β*(H x - G x)) s t := by
  let W (x : Y) := Real.exp (-β * H x)
  let A (x : Y) := β * (H x - F x)
  let B (x : Y) := β * (H x - G x)
  have hw : Continuous W := (continuous_const.mul hh).rexp
  have ha : Continuous A := continuous_const.mul (hh.sub hf)
  have hb : Continuous B := continuous_const.mul (hh.sub hg)
  have corner (s t : ℝ) (E : Y → ℝ) (he : ∀ x, -β * H x + (s*A x + t*B x) = -β * E x) :
      Real.log (Seam.tilt μ W A B s t) = free μ β E := by
    apply congrArg Real.log
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [W]
    rw [← Real.exp_add, he]
  obtain ⟨s,hs',t,ht',he⟩ := Seam.rectangle μ hw (fun _ => Real.exp_pos _) ha hb
  rw [corner 0 0 H (by intro x; ring), corner 1 0 F (by intro x; unfold A; ring),
    corner 0 1 G (by intro x; unfold B; ring), corner 1 1 L (by
      intro x
      unfold A B
      rw [show L x = F x + G x - H x from eq_sub_of_add_eq (hs x)]
      ring)] at he
  refine ⟨s,hs',t,ht',?_⟩
  change _ = Seam.mixed μ W A B s t
  linarith only [he]

end Slice
