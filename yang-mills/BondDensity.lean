import BondSwap

/-! Unnormalized joint Wilson weight of two independent replicas. -/
noncomputable section
namespace Bond
open YangMills (GaugeGroup)
open MeasureTheory
open scoped WilsonCut

def density {g : GaugeGroup} {l : Rect.Size} (β : ℝ) (z : Twins g l) :=
  Real.exp (-β * Rect.wilsonEnergy z.1) * Real.exp (-β * Rect.wilsonEnergy z.2)

theorem density_cont (g : GaugeGroup) (l : Rect.Size) (β : ℝ) :
    Continuous (density (g:=g) (l:=l) β) := by
  have hc : Continuous (fun U : Rect.Configuration g l =>
      Real.exp (-β * Rect.wilsonEnergy U)) := (continuous_const.mul (Rect.continuous_energy g l)).rexp
  exact (hc.comp continuous_fst).mul (hc.comp continuous_snd)

theorem density_integral {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) (l : Rect.Size) :
    (∫ z, density β z ∂(Rect.prior g l μ).prod (Rect.prior g l μ)) =
      (Rect.normalizer μ l β)^2 := by
  let W (U : Rect.Configuration g l) := Real.exp (-β * Rect.wilsonEnergy U)
  rw [sq]
  exact integral_prod_mul W W

variable {g : GaugeGroup} {l : Rect.Size}
    {f : Rect.Configuration g l → Rect.Configuration g l → ℝ}

theorem view_cont (h : ℕ+) (j : Fin 2) :
    Continuous (Rect.view (g:=g) (l:=l) h.val j) := by
  apply continuous_pi
  intro e
  exact continuous_apply (e.1 + Rect.center l h.val j, e.2)

theorem direct_cont (h : ℕ+) (hc : Continuous (Function.uncurry f)) :
    Continuous (direct h f) := by
  let V := fun z : Twins g l =>
    (Rect.view h.val (1:Fin 2) z.1, Rect.view h.val (0:Fin 2) z.1)
  have hv : Continuous V :=
    ((view_cont h 1).comp continuous_fst).prodMk ((view_cont h 0).comp continuous_fst)
  change Continuous (Function.uncurry f ∘ V)
  exact hc.comp hv

theorem crossed_cont (h : ℕ+) (hc : Continuous (Function.uncurry f)) :
    Continuous (crossed h f) := by
  let V := fun z : Twins g l =>
    (Rect.view h.val (1:Fin 2) z.2, Rect.view h.val (0:Fin 2) z.1)
  have hv : Continuous V :=
    ((view_cont h 1).comp continuous_snd).prodMk ((view_cont h 0).comp continuous_fst)
  change Continuous (Function.uncurry f ∘ V)
  exact hc.comp hv

end Bond
