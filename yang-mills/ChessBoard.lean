import ChessReflect
import ChessSpread
import OrbitBand

/-! Chessboard estimate. One marked cell costs at most one site's
share of the log inverse partition function, uniformly in the pattern. -/
noncomputable section
namespace Chess
open MeasureTheory Filter
open YangMills (GaugeGroup)
open scoped Classical WilsonCut Topology

variable {g : GaugeGroup} {l : Rect.Size}
variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

def price (β : ℝ) (l : Rect.Size) :=
  - Real.log (Rect.normalizer μ l β) / (Fintype.card (Rect.Site l) : ℝ)

theorem log_bound (β : ℝ) (hl : ∀ a, Even (l a).val) (s : Pattern l) :
    Real.log (tilted μ β (β/16) s) - Real.log (Rect.normalizer μ l β) -
      count s * price μ β l ≤ 0 := by
  let t := β/16
  let f (r : Pattern l) := Real.log (tilted μ β t r) - Real.log (Rect.normalizer μ l β) -
    count r * price μ β l
  refine spread hl f ?_ ?_ ?_ ?_ s
  · intro v u
    simp only [f,tilted_shift,shift_count]
  · intro a u
    have hp := tilted_pos (l:=l) μ β t
    have he := Real.log_le_log (pow_pos (hp u) 2) (tilted_double μ β t (hl a) u)
    rw [Real.log_pow,Real.log_mul (hp _).ne' (hp _).ne',Nat.cast_ofNat] at he
    dsimp only [f]
    linarith only [he,congrArg (fun v => v * price μ β l) (count_copy (hl a) u)]
  · simp [f,empty,count]
  · have hv : (Fintype.card (Rect.Site l):ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp only [f,t,all,Real.log_one,count,if_true,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,price,mul_div_cancel₀ _ hv]
    simp

theorem tilted_bound (β : ℝ) (hl : ∀ a, Even (l a).val) (s : Pattern l) :
    tilted μ β (β/16) s ≤ Rect.normalizer μ l β * Real.exp (count s * price μ β l) := by
  rw [← Real.log_le_log_iff (tilted_pos μ β _ _) (mul_pos (Rect.positive μ β l) (Real.exp_pos _)),
    Real.log_mul (Rect.positive μ β l).ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith only [log_bound μ β hl s]

theorem cheap {q δ : ℝ} (hq : 0 < q) (hd : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ l : Rect.Size,
      Real.exp (price μ β l - β / 16 * δ) ≤ q := by
  obtain ⟨A,B,_,_,hr⟩ := Orbit.rate μ
  filter_upwards [eventually_ge_atTop (1:ℝ),Orbit.upper_margin A B (-Real.log q),
    Orbit.top_zero.eventually (gt_mem_nhds (show 0 < δ/16 by positivity))] with β hb he ht l
  have hv : 0 < (Fintype.card (Rect.Site l):ℝ) := by positivity
  have hp : price μ β l ≤ A + B * Real.log β := by
    rw [price,div_le_iff₀ hv]
    linarith only [hr β hb l]
  rw [← Real.le_log_iff_exp_le hq]
  linarith only [hp,he,mul_le_mul_of_nonneg_left ht.le (zero_le_one.trans hb)]

end Chess
