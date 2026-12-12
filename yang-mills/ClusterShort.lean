import ClusterWave
import ClusterRankNorm

/-! A variational upper test for the four short boxes. No labels or
choice of ordering of individual eigenvalues are needed. -/
noncomputable section
namespace Cluster
open MeasureTheory Pressure
open YangMills (GaugeGroup)
open scoped WilsonCut

def Approx {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (v : X → X → ℝ) (k : ℕ+) : Prop :=
  ∃ u : Fin k.val → X → ℝ, (∀ i, Continuous (u i)) ∧
    (∫ x, ∫ y, (trial (k:=k) u x y)^2 ∂μ ∂μ) ≤ 1 ∧
    1 - 1/(240000 * factor k) ≤ overlap (k:=k) μ v u

private theorem log_high {p a : ℝ} {k : ℕ+} (hp : 0 < p)
    (ha : 1 - 1/(240000 * factor k) ≤ a) (hm : a^4 ≤ (k.val:ℝ) * p) :
    factor k * (-Real.log p - Real.log (k.val:ℝ)) ≤ 1/30000 := by
  have hk : 0 < (k.val:ℝ) := Nat.cast_pos.mpr k.property
  have hf := factor_pos k
  have ht : 1/(240000 * factor k) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [factor_large k]
  have ha' : 1/2 ≤ a := by linarith
  have h0 : 0 < a := by linarith
  have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [Real.log_inv] at hx
  have hy : a⁻¹ - 1 ≤ 2/(240000 * factor k) := by
    rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ h0]
    have hh := mul_le_mul_of_nonneg_left ha'
      (show 0 ≤ 2/(240000 * factor k) by positivity)
    rw [show 2/(240000 * factor k) * (1/2) = 1/(240000 * factor k) by ring] at hh
    linarith only [ha,hh]
  have hl := Real.log_le_log (pow_pos h0 4) hm
  rw [Real.log_pow,Real.log_mul hk.ne' hp.ne',Nat.cast_ofNat] at hl
  have hz := (le_div_iff₀ (by positivity : 0 < 240000 * factor k)).mp (hx.trans hy)
  linarith only [hz,mul_le_mul_of_nonneg_left hl hf.le]

theorem Approx.upper {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {v : X → X → ℝ} {k : ℕ+}
    (h : Approx μ v k) (hv : Slice.State μ v) :
    factor k * (-Real.log (Slice.purity μ v) - Real.log (k.val:ℝ)) ≤ 1/30000 := by
  obtain ⟨u,hu,hn,ha⟩ := h
  have hp : 0 < Slice.purity μ v :=
    (pow_pos (Slice.affinity_pos hv) 4).trans_le (Slice.sandwich hv).2.2.1
  exact log_high hp ha (rank_norm (k:=k) hv hu hn)

theorem from_axes {f : Box → ℝ} {k : ℕ+} {s : ℕ}
    (h : ∀ i : Fin 4, factor k * gap f k (Seam.step s i) i ≤ 1/30000) :
    Start f k s := by
  let u (x : Box) := factor k * (f x - Real.log (k.val:ℝ))
  have ht := Seam.telescope u s (1/30000) (by
    intro i
    have he := h i
    unfold u
    unfold gap at he
    linarith only [he])
  unfold Start test
  unfold test u at ht
  linarith only [ht]

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) (d h k : ℕ+)

def Short : Prop :=
  ∀ i : Fin 4,
    let x := Seam.step (2*h.val) i
    Approx (Rect.prior g (Rect.oriented d x i) μ) (amplitude μ β d h x i) k

theorem short_start [μ.IsHaarMeasure] (hs : Short μ β d h k) :
    Start (Rect.logZ μ β d) k (2*h.val) := by
  apply from_axes
  intro i
  have hx : cube 2 ≤ Seam.step (2*h.val) i :=
    (show cube 2 ≤ cube (2*h.val) from fun _ => Nat.le_mul_of_pos_right _ h.property).trans
      (Seam.step_ge _ _)
  have hi := Seam.step_current (2*h.val) i
  rw [gap_eq μ β d h _ i k hx hi]
  exact (hs i).upper (state μ β d h _ i hx hi)

end Cluster
