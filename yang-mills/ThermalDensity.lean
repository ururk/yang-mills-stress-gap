import ThermalHalves
import CutForm
import ThermalProduct
import ThermalWords

/-! Exact calculation of a marked periodic Wilson expectation by gluing
the two-unit strips. The empty partition factor is kept throughout. -/
noncomputable section
namespace WilsonStrip
open WilsonCut YangMills YangMills.Wilson Thermal MeasureTheory
open scoped Classical
variable {g : GaugeGroup} {l : ℕ+} {H : ℕ} [NeZero H]

theorem product_density (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d) (hH : 2 ≤ H)
    (β : ℝ) (z : Samples g l H) (F : Fin H → Triple (Configuration g l)) :
    (∏ i : Fin H, localFactor (boltz g l d β) (F i) (z.1 i) (z.1 (i+1))
       (z.2.1 i) (z.2.2.1 i) (z.2.2.2 i)) =
    (Real.exp (-β * wilsonEnergy (assemble d hd hl z)) : ℂ) *
      ∏ i : Fin H, F i (z.2.1 i,z.2.2.1 i,z.2.2.2 i) := by
  simp only [localFactor,boltz_star]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← tiled d hd hl hH, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hdl : d < l.val := by
    have h := Nat.mul_le_mul_right d (show 4 ≤ 2*H by omega)
    omega
  rw [energy_eq d hdl _ _ (right_half d hd hl hH z i),
    energy_eq d hdl _ _ (left_half d hd hl hH z i),
    mul_add, Real.exp_add, Complex.ofReal_mul, mul_comm]
  rfl

def normalizer (μ : Measure g.image) (l : ℕ+) (β : ℝ) :=
  ∫ U : Configuration g l, Real.exp (-β * wilsonEnergy U) ∂prior g l μ

theorem evaluate (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d) (hH : 2 ≤ H)
    (β : ℝ) (F : Fin H → Triple (Configuration g l)) (f : Configuration g l → ℂ)
    (hf : Continuous f) (he : ∀ z : Samples g l H,
      (∏ i : Fin H, F i (z.2.1 i,z.2.2.1 i,z.2.2.2 i)) = f (assemble d hd hl z)) :
    loop (prior g l μ) id
      (List.ofFn fun i : Fin H => strip (prior g l μ) (boltz g l d β) (F i)) =
    normalizer μ l β * (∫ U, f U ∂wilsonLaw g l β μ).re := by
  rw [loop_integral (prior g l μ) (boltz g l d β) _ (by simp) F (by intro i; simp)]
  simp_rw [product_density d hd hl hH β _ F,he]
  let funU : Configuration g l → ℂ := fun U => (Real.exp (-β * wilsonEnergy U) : ℂ) * f U
  have hcont : Continuous funU :=
    (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_energy g l)).rexp).mul hf
  have hmp := assemble_mp μ d hd hl
  have hi := integral_map (μ := arraysLaw (Fin H) (prior g l μ))
    hmp.measurable.aemeasurable hcont.aestronglyMeasurable
  rw [hmp.map_eq] at hi
  rw [wilson_integral]
  change (∫ z, funU (assemble d hd hl z) ∂arraysLaw (Fin H) (prior g l μ)).re =
    normalizer μ l β * ((∫ U, funU U ∂prior g l μ) / (normalizer μ l β : ℂ)).re
  have hz : (normalizer μ l β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (partition_pos g l β μ).ne'
  rw [← hi,← Complex.re_ofReal_mul, mul_div_cancel₀ _ hz]

theorem partition_eq (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d) (hH : 2 ≤ H) (β : ℝ) :
    partition (prior g l μ) (strip (prior g l μ) (boltz g l d β) 1) H =
      normalizer μ l β := by
  let _ := wilson_probability g l β μ
  rw [partition,empty_list]
  simpa using evaluate μ d hd hl hH β (fun _ => 1) (fun _ => 1)
    continuous_const (fun _ => by simp)

end WilsonStrip
