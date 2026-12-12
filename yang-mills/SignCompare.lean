import SignFlat
import SignWeight
import SignSplit
import SignSlope
import ScaleWindow

/-!
The sign factor adds a volume term and a constant to the logarithm
of the partition function. Its remaining contribution tends to zero
uniformly on each fixed range of physical box sizes.
-/
noncomputable section
namespace Signs
open MeasureTheory Filter YangMills YangMills.Wilson Pressure WilsonStrip
open scoped Topology WilsonCut

variable {g h : GaugeGroup} {c r : ℝ}

def a (d : ℕ+) : ℝ := -48 * (d.val : ℝ)^4 * Real.log 2

theorem card_sites (d : ℕ+) {x : Box} (hx : cube 2 ≤ x) :
    (Fintype.card (Rect.Site (Rect.sizes d x)) : ℝ) = 16 * vol x * (d.val : ℝ)^4 := by
  have hs (i : Axis) : (Rect.sizes d x i).val = 2 * x i * d.val := by
    have hi : 2 ≤ x i := hx i
    simp [Rect.sizes, max_eq_left (by omega : 1 ≤ x i)]
  unfold Rect.Site
  rw [Fintype.card_pi, Nat.cast_prod]
  simp only [ZMod.card, hs, Nat.cast_mul, Nat.cast_ofNat, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, show Fintype.card Axis = 4 from Fintype.card_fin 4]
  unfold vol
  ring

theorem log_split (S : Split g h c r) (μ : Measure g.image) (ν : Measure h.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (β : ℝ) (d : ℕ+) {x : Box} (hx : cube 2 ≤ x) :
    0 ≤ Rect.logZ μ β d x - Rect.logZ ν (c*β) d x - (a d * vol x + 3*Real.log 2) ∧
    Rect.logZ μ β d x - Rect.logZ ν (c*β) d x - (a d * vol x + 3*Real.log 2) ≤
      96 * vol x * ((d.val : ℝ)^4 * Real.exp (-r * β)) := by
  have hh := cost (Rect.sizes d x) (Real.exp_pos (-r * β)) (flat_count _)
  rw [card_sites d hx] at hh
  unfold Rect.logZ
  rw [factor S μ ν, Real.log_mul (Rect.positive ν (c*β) _).ne'
    (partition_pos _ (Real.exp_pos _)).ne', add_sub_cancel_left]
  unfold a
  constructor <;> linarith only [hh.1, hh.2]

variable {B : Maxwell.Reference g} {C : WilsonFamily g}

theorem fits_at (S : Split g h c r) (ν : Measure h.image)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (W : WilsonData B C)
    (hr : 0 < r) (hs : 4 < r * (2 * wilsonOneLoop B)) (p H : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Box, cube 2 ≤ x → x ≤ cube (H*3) →
      0 ≤ boxes C N p x - Rect.logZ ν (c*C.beta N p) (C.denominator N) x -
        (a (C.denominator N) * vol x + 3*Real.log 2) ∧
      boxes C N p x - Rect.logZ ν (c*C.beta N p) (C.denominator N) x -
        (a (C.denominator N) * vol x + 3*Real.log 2) ≤ ε := by
  let _ := C.probability
  let _ := C.invariantHaar
  have hm := (suppression W hr hs p).const_mul (96 * vol (cube (H*3)))
  rw [mul_zero] at hm
  filter_upwards [hm.eventually (gt_mem_nhds hε)] with N hN x hx htop
  obtain ⟨hl,hu⟩ := log_split S C.haar ν (C.beta N p) (C.denominator N) hx
  have hv : vol x ≤ vol (cube (H*3)) :=
    Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => Nat.cast_le.mpr (htop i))
  exact ⟨hl, hu.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 96)) (by positivity)).trans hN.le)⟩

theorem fits (S : Split g h c r) (ν : Measure h.image)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (W : WilsonData B C)
    (hr : 0 < r) (hs : 4 < r * (2 * wilsonOneLoop B)) (p H : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      Pressure.Fits (boxes C N p) (Rect.logZ ν (c*C.beta N p) (C.denominator N)) H ε := by
  filter_upwards [fits_at S ν W hr hs p H hε] with N hN
  refine ⟨a (C.denominator N), 3*Real.log 2, ?_⟩
  intro x hx hu
  rw [abs_of_nonneg (hN x hx hu).1]
  exact (hN x hx hu).2

end Signs
