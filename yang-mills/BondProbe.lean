import BondSwap
import SliceTerminal

/-! A single bounded continuous probe detects the affinity deficit
between the two-slice law and the product of its marginals. -/
noncomputable section
namespace Bond
open MeasureTheory Slice
open YangMills (GaugeGroup)
open scoped WilsonCut

private theorem probe_point {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a^2 - (b*c)^2) * (a / (a + b*c)) = a^2 - a*b*c := by
  rw [← mul_div_assoc, div_eq_iff (add_pos ha (mul_pos hb hc)).ne']
  ring

private theorem probe_integral {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {v : X → X → ℝ} (hv : State μ v) :
    (∫ x, ∫ y, ((v x y)^2 - (row μ v x * row μ v y)^2) *
      (v x y / (v x y + row μ v x * row μ v y)) ∂μ ∂μ) = 1 - affinity μ v := by
  have hi := compact_int (μ:=μ.prod μ) (joint_cont hv)
  have hj := compact_int (μ:=μ.prod μ) (root_cont hv)
  rw [← joint_norm hv, ← root_eq hv, ← integral_sub hi hj,
    integral_prod _ (hi.sub' hj)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact integral_congr_ae (ae_of_all _ fun y =>
    probe_point (hv.pos x y) (row_pos hv x) (row_pos hv y))

theorem probe {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] (β : ℝ) (h : ℕ+) (i : Fin 4) :
    let l := shape h i
    let ν := prior μ h i
    let v := amplitude μ β h i
    ∃ f : Rect.Configuration g l → Rect.Configuration g l → ℝ,
      Continuous (Function.uncurry f) ∧ Local h f ∧ (∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) ∧
      (∫ x, ∫ y, ((v x y)^2 - (row ν v x * row ν v y)^2) * f x y ∂ν ∂ν) =
        1 - score μ β h i := by
  let ν := prior μ h i
  let v := amplitude μ β h i
  let r := row ν v
  have hv : State ν v := state μ β h i
  have hr : Continuous r := row_cont hv
  have hm (x y) : 0 < r x * r y := mul_pos (row_pos hv x) (row_pos hv y)
  have hd (x y) : 0 < v x y + r x * r y := add_pos (hv.pos x y) (hm x y)
  refine ⟨fun x y => v x y / (v x y + r x * r y), ?_, ?_, ?_, probe_integral hv⟩
  · exact hv.cont.div (hv.cont.add ((hr.comp continuous_fst).mul (hr.comp continuous_snd)))
      (fun p => (hd p.1 p.2).ne')
  · intro x x' y y' hx hy
    have he : v x y = v x' y' := wave_local μ β h hx hy
    have hx' : r x = r x' := row_local μ β h i x x' hx
    have hy' : r y = r y' := row_local μ β h i y y' hy
    simp only [he, hx', hy']
  · intro x y
    exact ⟨(div_pos (hv.pos x y) (hd x y)).le,
      (div_le_one (hd x y)).mpr (le_add_of_nonneg_right (hm x y).le)⟩

end Bond
