import ClusterAxis
import ClusterPad
import ClusterMono

/-! Multiplicity-corrected finite-volume pressure obeys a quadratic
doubling bound up to the requested cutoff. -/
noncomputable section
namespace Cluster
open Pressure MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut

private theorem scale_square {x y a b : ℝ} (k : ℕ+)
    (hs : y ≤ 8 * coeff k * (x+a)^2) (ha : a^2 ≤ 4*(x+a)^2)
    (hb : b ≤ a^2) : factor k * (y + b) ≤ 2 * (factor k * (x+a))^2 := by
  have hh : 8*coeff k + 4 ≤ 2*factor k := by
    unfold factor
    linarith only [coeff_pos k]
  have hx : y + b ≤ 2*factor k * (x+a)^2 := by
    linarith only [hs,ha,hb,mul_le_mul_of_nonneg_right hh (sq_nonneg (x+a))]
  linarith only [mul_le_mul_of_nonneg_left hx (factor_pos k).le]

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) (d k : ℕ+) {q : ℝ} {b : ℕ}

theorem pressure_law (hb : 2 ≤ b) (hq : 0 < q) (hu : q ≤ 1/2)
    (hf : Floor (Rect.logZ μ β d) k b (q^(2*b))) :
    Law (corrected (Rect.logZ μ β d) k q ∘ clip b) := by
  apply law hb
  refine ⟨fun hx h hy => mono μ β d k hq hu hf hx h hy,?_⟩
  intro x i hx hy hs
  rw [corrected_drop _ _ _ hx] at hs
  rw [corrected_drop _ _ _ (hx.trans (grow _ _)),corrected_drop _ _ _ hx]
  have hy' : x ≤ cube (2*b) := hy.trans (fun _ => show b ≤ 2*b by omega)
  obtain ⟨hl,hd⟩ := bump_bounds hq hu hx hy' i
  obtain ⟨hm,hw⟩ := cost_control (pow_pos hq _) hl (hf x hx hy' i)
  exact scale_square k (axis μ β d k hx i hm hs) hw hd

end Cluster
