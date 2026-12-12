import BalanceEntropy
import BalancePair
import SlicePhysical
import SliceScale

/-! Convert the log density of the physical pair into its entropy.
The other coordinates in the two arguments have no effect. -/
noncomputable section
namespace Balance
open MeasureTheory Slice
open YangMills (GaugeGroup)
open scoped WilsonCut

theorem sites (h : ℕ+) (i : Fin 4) :
    Fintype.card (Rect.Site (shape h i)) = 16 * 2^i.val * (2*h.val)^4 := by
  have he := boundary_card h i
  rw [boundary_card_eq] at he
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [← he]
  ring

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) (h : ℕ+) (i : Fin 4)

def likelihood (U : Rect.Configuration g (shape h i)) :=
  (amplitude μ β h i (Rect.view h.val (1 : Fin 2) U) (Rect.view h.val (0 : Fin 2) U))^2

def single := marginalKL (prior μ h i) (amplitude μ β h i)

theorem local_eq (x x' y y' : Rect.Configuration g (shape h i))
    (hx : ∀ e, Rect.atSlice h.val e → x e = x' e)
    (hy : ∀ e, Rect.atSlice h.val e → y e = y' e) :
    amplitude μ β h i x y ^ 2 = amplitude μ β h i x' y' ^ 2 :=
  congrArg (· ^ 2) (wave_local μ β h hx hy)

variable [μ.IsHaarMeasure]

theorem likelihood_cont : Continuous (likelihood μ β h i) := by
  have hc (j : Fin 2) :
      Continuous (Rect.view (g:=g) (l:=shape h i) h.val j) :=
    continuous_pi fun e => continuous_apply (e.1 + Rect.center (shape h i) h.val j, e.2)
  let V := fun U : Rect.Configuration g (shape h i) =>
    (Rect.view h.val (1 : Fin 2) U, Rect.view h.val (0 : Fin 2) U)
  have hv : Continuous V := (hc 1).prodMk (hc 0)
  have he : likelihood μ β h i = joint (amplitude μ β h i) ∘ V := rfl
  rw [he]
  exact (joint_cont (state μ β h i)).comp hv

theorem log_mean : Orbit.expect μ β (fun U => Real.log (likelihood μ β h i U)) =
    information μ β h i + 2 * single μ β h i := by
  have hv := state μ β h i
  have hc := (joint_cont hv).log (fun z => (joint_pos hv z).ne')
  have hi := pair_eq hv
  have hj : Integrable (fun z => joint (amplitude μ β h i) z *
      Real.log (joint (amplitude μ β h i) z)) ((prior μ h i).prod (prior μ h i)) :=
    compact_int ((joint_cont hv).mul hc)
  rw [integral_prod _ hj] at hi
  refine Eq.trans (Eq.symm ?_) hi
  exact physical_joint μ β h (shape_time h i)
    (A := fun x y => Real.log (amplitude μ β h i x y ^ 2)) hc
    (fun x x' y y' hx hy => congrArg Real.log (local_eq μ β h i x x' y y' hx hy))

omit [μ.IsHaarMeasure] in
theorem average_nonneg (l : Rect.Size) :
    0 ≤ Orbit.expect μ β (fun U : Rect.Configuration g l => Rect.wilsonEnergy U) :=
  div_nonneg (integral_nonneg fun U =>
    mul_nonneg (Real.exp_pos _).le (Orbit.wilson_nonneg U)) (Rect.positive μ β l).le

end Balance
