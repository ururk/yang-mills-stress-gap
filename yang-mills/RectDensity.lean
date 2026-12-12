import RectHalves
import ThermalProduct
import ThermalWords

/-! Gluing an arbitrary rectangular section. The number of strips
only fixes the length in the chosen time direction. -/

noncomputable section
namespace Rect
open YangMills (GaugeGroup timeAxis)
open Thermal MeasureTheory
open scoped WilsonCut

variable {g : GaugeGroup} {l : Size} {H : ℕ} [NeZero H]

theorem product_density (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d)
    (hH : 2 ≤ H) (β : ℝ) (z : Samples g l H) :
    (∏ i : Fin H, localFactor (boltz g l d β) 1 (z.1 i) (z.1 (i+1))
       (z.2.1 i) (z.2.2.1 i) (z.2.2.2 i)) =
    (Real.exp (-β * wilsonEnergy (assemble d hd hl z)) : ℂ) := by
  simp only [localFactor, boltz_star, ContinuousMap.one_apply, mul_one]
  rw [← tiled d hd hl hH, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hdl : d < (l timeAxis).val := by
    have h := Nat.mul_le_mul_right d (show 4 ≤ 2*H by omega)
    omega
  rw [energy_eq d hdl _ _ (right_half d hd hl hH z i),
    energy_eq d hdl _ _ (left_half d hd hl hH z i),
    mul_add, Real.exp_add, Complex.ofReal_mul, mul_comm]
  rfl

theorem partition_eq (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d) (hH : 2 ≤ H) (β : ℝ) :
    partition (prior g l μ) (strip (prior g l μ) (boltz g l d β) 1) H =
      normalizer μ l β := by
  rw [partition, empty_list, loop_integral (prior g l μ) (boltz g l d β) _ (by simp)
    (fun _ : Fin H => 1) (by intro i; simp)]
  simp_rw [product_density d hd hl hH β]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  have hc : Continuous (fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)) :=
    (continuous_const.mul (continuous_energy g l)).rexp
  have hm := assemble_mp μ d hd hl
  have hi := integral_map (μ := arraysLaw (Fin H) (prior g l μ))
    hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi.symm

end Rect
