import RectDensity
import ThermalWords

/-! The action of one strip consists of two reflected plaquette sums.
The transfer formula holds for separate real couplings on all strips. -/

noncomputable section
namespace Seam
open YangMills (GaugeGroup timeAxis)
open Thermal Rect MeasureTheory
open scoped WilsonCut Matrix.Norms.Frobenius

variable {g : GaugeGroup} {l : Rect.Size} {H : ℕ}

def layer (d : ℕ) (i : Fin H) (U : Rect.Configuration g l) : ℝ :=
  energy d (view d i U) + energy d (timeMirrorLinks (view d i U))

theorem layer_continuous (g : GaugeGroup) (l : Rect.Size) (d : ℕ) (i : Fin H) :
    Continuous (layer (g := g) (l := l) d i) := by
  have hv : Continuous (view (g := g) (l := l) d i) :=
    continuous_pi fun e => continuous_apply (e.1 + center l d i, e.2)
  have hr : Continuous (timeMirrorLinks (g := g) (l := l)) := by
    refine continuous_pi fun e => ?_
    by_cases he : e.2 = timeAxis
    · simp only [timeMirrorLinks, if_pos he]
      exact (continuous_apply _).inv
    simp only [timeMirrorLinks, if_neg he]
    exact continuous_apply _
  exact ((energy_continuous g l d).comp hv).add ((energy_continuous g l d).comp (hr.comp hv))

variable [NeZero H]

theorem layer_sum (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d)
    (hH : 2 ≤ H) (U : Rect.Configuration g l) :
    (∑ i : Fin H, layer d i U) = Rect.wilsonEnergy U :=
  tiled d hd hl hH U

private theorem varying_product (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d)
    (hH : 2 ≤ H) (b : Fin H → ℝ) (z : Samples g l H) :
    (∏ i : Fin H, localFactor (boltz g l d (b i)) 1 (z.1 i) (z.1 (i+1))
       (z.2.1 i) (z.2.2.1 i) (z.2.2.2 i)) =
    (Real.exp (∑ i : Fin H, -b i * layer d i (assemble d hd hl z)) : ℂ) := by
  simp only [localFactor, boltz_star, ContinuousMap.one_apply, mul_one]
  rw [Real.exp_sum, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hdl : d < (l timeAxis).val := by
    have h := Nat.mul_le_mul_right d (show 4 ≤ 2*H by omega)
    omega
  rw [layer, energy_eq d hdl _ _ (right_half d hd hl hH z i),
    energy_eq d hdl _ _ (left_half d hd hl hH z i),
    mul_add, Real.exp_add, Complex.ofReal_mul, mul_comm]
  rfl

theorem varying_partition (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (d : ℕ) (hd : 0 < d) (hl : (l timeAxis).val = 2*H*d) (hH : 2 ≤ H) (b : Fin H → ℝ) :
    loop (prior g l μ) id (List.ofFn fun i : Fin H => strip (prior g l μ) (boltz g l d (b i)) 1) =
      ∫ U, Real.exp (∑ i : Fin H, -b i * layer d i U) ∂(prior g l μ) := by
  rw [varying (prior g l μ) (fun i => boltz g l d (b i)) _ (by simp)
    (fun _ : Fin H => 1) (by intro i; simp)]
  simp_rw [varying_product d hd hl hH b]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  have hc : Continuous (fun U : Rect.Configuration g l =>
      Real.exp (∑ i : Fin H, -b i * layer d i U)) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (layer_continuous g l d i)).rexp
  have hm := assemble_mp μ d hd hl
  have hi := integral_map (μ := arraysLaw (Fin H) (prior g l μ))
    hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi.symm

end Seam
