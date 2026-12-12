import ClusterBase
import SignCompare

/-! In a sign extension a linear volume term cancels from all pressure
differences. The constant term contributes log 8 on each axis. -/
noncomputable section
namespace Cluster
open MeasureTheory Filter YangMills YangMills.Wilson Pressure WilsonStrip
open scoped WilsonCut

private theorem axis_nonneg {f : Box → ℝ} (hl : Law (normalized f))
    {x : Box} (hx : cube 2 ≤ x) (i : Fin 4) : 0 ≤ 2*f x - f (doubleAt x i) := by
  rw [← normalized_drop f hx]
  exact mul_nonneg (mul_pos (by norm_num) (vol_pos hx)).le
    (sub_nonneg.mpr (hl.mono hx (grow x i)))

private theorem transfer {f u : Box → ℝ} {k : ℕ+} {b s : ℕ} {a ε δ : ℝ}
    (hl : Law (normalized u)) (hs : 2 ≤ s) (he : δ ≤ ε)
    (hd : δ ≤ 1/4000 / (factor k * 16))
    (h : ∀ x : Box, cube 2 ≤ x → x ≤ cube ((2*b+s)*3) →
      0 ≤ f x - u x - (a * vol x + Real.log (k.val:ℝ)) ∧
      f x - u x - (a * vol x + Real.log (k.val:ℝ)) ≤ δ)
    (ht : factor k * test u s ≤ 1/4000) : Plateau f k s b ε := by
  constructor
  · have small := (h (cube s) (fun _ => hs) (fun _ => by dsimp [cube]; omega)).2
    have large := (h (cube (2*s)) (fun _ => by dsimp [cube]; omega)
      (fun _ => by dsimp [cube]; omega)).1
    have hv : vol (cube (2*s)) = 16 * vol (cube s) := by
      simp [vol,cube]
      ring
    rw [hv] at large
    have hu : test f s - 15 * Real.log (k.val:ℝ) ≤ test u s + 16 * δ := by
      unfold test
      linarith only [small,large]
    have hp := factor_pos k
    have hb := (le_div_iff₀ (show 0 < factor k * 16 by positivity)).mp hd
    unfold Start
    linarith only [ht,hb,mul_le_mul_of_nonneg_left hu hp.le]
  · intro x hx hb i
    have hdbl : doubleAt x i ≤ cube ((2*b+s)*3) := by
      intro j
      have hi : x i ≤ 2*b := hb i
      have hj : x j ≤ 2*b := hb j
      simp only [doubleAt,cube,Function.update_apply]
      split <;> omega
    have small := (h x hx ((grow x i).trans hdbl)).1
    have large := (h (doubleAt x i) (hx.trans (grow x i)) hdbl).2
    rw [vol_double] at large
    unfold gap
    linarith only [he, small, large, axis_nonneg hl hx i]

variable {g h : GaugeGroup} {c r : ℝ} {B : Maxwell.Reference g} {C : WilsonFamily g}

theorem sign_at (S : Signs.Split g h c r) (ν : Measure h.image)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (W : WilsonData B C)
    (hr : 0 < r) (hslope : 4 < r * (2 * wilsonOneLoop B)) (p b s : ℕ)
    (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, factor 8 * test (Rect.logZ ν (c*C.beta N p) (C.denominator N)) s ≤
      1/4000 → Plateau (boxes C N p) 8 s b ε := by
  let δ := min ε (1/4000 / (factor 8 * 16))
  have hd : 0 < δ := lt_min hε (div_pos (by norm_num)
    (mul_pos (factor_pos 8) (by norm_num)))
  have hlog : Real.log ((8 : ℕ+).val : ℝ) = 3 * Real.log 2 := by
    rw [show ((8 : ℕ+).val : ℝ) = (2:ℝ)^3 by norm_num,Real.log_pow]
    norm_num
  filter_upwards [Signs.fits_at S ν W hr hslope p (2*b+s) hd] with N hN
  refine transfer (a := Signs.a (C.denominator N)) (δ := δ)
    (Rect.pressure_law ν (c*C.beta N p) (C.denominator N)) hs
    (min_le_left _ _) (min_le_right _ _) ?_
  simpa only [hlog] using hN

theorem one_at (C : WilsonFamily g) (N p b s : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (ht : factor 1 * test (boxes C N p) s ≤ 1/2000) :
    Plateau (boxes C N p) 1 s b ε := by
  let _ := C.probability
  let _ := C.invariantHaar
  have hl : Law (normalized (boxes C N p)) :=
    Rect.pressure_law C.haar (C.beta N p) (C.denominator N)
  constructor
  · simpa [Start] using ht
  intro x hx _ i
  simpa [gap] using (neg_nonpos.mpr hε).trans (axis_nonneg hl hx i)

end Cluster
