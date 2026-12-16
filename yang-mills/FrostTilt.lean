import FrostBase
import ChessTail

/-! A chessboard tilt by half the coupling pays the pressure difference
between two positive couplings. In each cell the two unused bits give
four copies of every face anchored at the lower corner. -/
noncomputable section
namespace Frost
open MeasureTheory Finset
open YangMills (GaugeGroup Directions)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

private theorem four_copies (x : Rect.Site l) (d : Directions) (U : Rect.Configuration g l) :
    4 * Seam.observable (x,d) U ≤
      ∑ b : Chess.Bits, Seam.observable (x + Chess.corner l d b,d) U := by
  let τ (b : Bool × Bool) : Chess.Bits := fun a =>
    if a = d.val.1 then b.1 else if a = d.val.2 then b.2 else false
  have hne : d.val.2 ≠ d.val.1 := d.property.ne'
  have hi : Function.Injective τ := by
    intro b c h
    exact Prod.ext (by simpa [τ] using congrFun h d.val.1)
      (by simpa [τ,hne] using congrFun h d.val.2)
  have hz (b : Bool × Bool) : Chess.corner l d (τ b) = 0 := by
    funext a
    by_cases h1 : a = d.val.1
    · simp [Chess.corner,h1]
    by_cases h2 : a = d.val.2 <;> simp [Chess.corner,τ,h1,h2]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image τ))
    (fun b _ _ => Mirror.face_nonneg _ U))
  rw [sum_image hi.injOn]
  simp only [hz,add_zero,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
  norm_num

theorem face_sum_le (S : Finset (Seam.Face l)) (U : Rect.Configuration g l) :
    4 * (∑ p ∈ S, Seam.observable p U) ≤ ∑ x ∈ S.image Prod.fst, Chess.cell x U := by
  have hs : S ⊆ (S.image Prod.fst) ×ˢ (univ : Finset Directions) :=
    fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp, mem_univ _⟩
  refine (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
    (fun p _ _ => Mirror.face_nonneg p U)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [sum_product,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun d _ => four_copies x d U

variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (β K : ℝ)

theorem tilted (hl : ∀ a, Even (l a).val)
    (hp : Real.log (Rect.normalizer μ l (β/2)) - Real.log (Rect.normalizer μ l β) ≤
      K * Fintype.card (Rect.Site l)) (s : Chess.Pattern l) :
    Chess.tilted μ β (β/32) s ≤ Rect.normalizer μ l β * Real.exp (Chess.count s * K) := by
  let t := β/32
  let f (r : Chess.Pattern l) := Real.log (Chess.tilted μ β t r) -
    Real.log (Rect.normalizer μ l β) - Chess.count r * K
  have hfull : Chess.tilted μ β t (l:=l) (fun _ => true) = Rect.normalizer μ l (β/2) := by
    unfold Chess.tilted Rect.normalizer
    apply integral_congr_ae
    refine ae_of_all _ fun U => ?_
    simp only [Chess.total,← Real.exp_add,t]
    congr 1
    ring
  rw [← Real.log_le_log_iff (Chess.tilted_pos μ β _ _)
    (mul_pos (Rect.positive μ β l) (Real.exp_pos _)),
    Real.log_mul (Rect.positive μ β l).ne' (Real.exp_pos _).ne',Real.log_exp]
  suffices f s ≤ 0 by unfold f t at this; linarith only [this]
  refine Chess.spread hl f ?_ ?_ ?_ ?_ s
  · intro v u
    simp only [f,Chess.tilted_shift,Chess.shift_count]
  · intro a u
    have hpos := Chess.tilted_pos (l:=l) μ β t
    have he := Real.log_le_log (pow_pos (hpos u) 2) (Chess.tilted_double μ β t (hl a) u)
    rw [Real.log_pow,Real.log_mul (hpos _).ne' (hpos _).ne',Nat.cast_ofNat] at he
    dsimp only [f]
    linarith only [he,congrArg (fun v => v * K) (Chess.count_copy (hl a) u)]
  · simp [f,Chess.empty,Chess.count]
  · simp only [f,hfull,Chess.count,if_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
    linarith only [hp]

omit [μ.IsHaarMeasure] in
private theorem price_nonneg (hb : 0 ≤ β)
    (hp : Real.log (Rect.normalizer μ l (β/2)) - Real.log (Rect.normalizer μ l β) ≤
      K * Fintype.card (Rect.Site l)) : 0 ≤ K := by
  have hm : Rect.normalizer μ l β ≤ Rect.normalizer μ l (β/2) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (Slice.compact_int (Seam.base_cont g l (β/2))) (ae_of_all _ fun U => ?_)
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hb]) (Orbit.wilson_nonneg U))
  exact nonneg_of_mul_nonneg_left ((sub_nonneg.mpr
    (Real.log_le_log (Rect.positive μ β l) hm)).trans hp) (by positivity)

theorem face_moment (hb : 0 ≤ β) (hl : ∀ a, Even (l a).val)
    (hp : Real.log (Rect.normalizer μ l (β/2)) - Real.log (Rect.normalizer μ l β) ≤
      K * Fintype.card (Rect.Site l)) (S : Finset (Seam.Face l)) :
    Orbit.expect μ β (fun U => Real.exp (β/8 * ∑ p ∈ S, Seam.observable p U)) ≤
      Real.exp ((S.card:ℝ) * K) := by
  let s : Chess.Pattern l := fun x => decide (x ∈ S.image Prod.fst)
  have hc : Chess.count s = ((S.image Prod.fst).card:ℝ) := by simp [Chess.count,s,-Finset.mem_image]
  have he (U : Rect.Configuration g l) :
      Chess.bill s U = ∑ x ∈ S.image Prod.fst, Chess.cell x U := by simp [Chess.bill,s,-Finset.mem_image]
  rw [Orbit.expect, div_le_iff₀ (Rect.positive μ β l),mul_comm (Real.exp _)]
  calc
    _ ≤ Chess.tilted μ β (β/32) s := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le
        (Real.exp_pos _).le) (Slice.compact_int ((Seam.base_cont g l β).mul
        (continuous_const.mul (Chess.bill_cont g s)).rexp)) (ae_of_all _ fun U => ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left (face_sum_le S U) hb]
    _ ≤ _ := (tilted μ β K hl hp s).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hc.trans_le
          (Nat.cast_le.mpr card_image_le)) (price_nonneg μ β K hb hp))) (Rect.positive μ β l).le)

theorem event_tail (hb : 0 ≤ β) (hl : ∀ a, Even (l a).val)
    (hp : Real.log (Rect.normalizer μ l (β/2)) - Real.log (Rect.normalizer μ l β) ≤
      K * Fintype.card (Rect.Site l)) (S : Finset (Seam.Face l)) (r : ℝ)
    {E : Set (Rect.Configuration g l)} (hs : ∀ U ∈ E, r ≤ ∑ p ∈ S, Seam.observable p U) :
    Orbit.expect μ β (E.indicator (fun _ => (1:ℝ))) ≤ Real.exp ((S.card:ℝ)*K - β/8*r) := by
  let W (U : Rect.Configuration g l) := Real.exp (-β * Rect.wilsonEnergy U)
  let A (U : Rect.Configuration g l) := Real.exp (β/8 * ∑ p ∈ S, Seam.observable p U)
  let c := Real.exp (-(β/8*r))
  have hi : Integrable (fun U => W U * A U) (Rect.prior g l μ) :=
    Slice.compact_int ((Seam.base_cont g l β).mul (continuous_const.mul
      (continuous_finsetSum _ fun p _ => Seam.observable_cont g p)).rexp)
  have hh (U : Rect.Configuration g l) : E.indicator (fun _ => (1:ℝ)) U ≤ A U * c := by
    by_cases hu : U ∈ E
    · unfold A c
      rw [Set.indicator_of_mem hu,← Real.exp_add,Real.one_le_exp_iff,← sub_eq_add_neg]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hs U hu) (by positivity))
    rw [Set.indicator_of_notMem hu]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  refine le_trans ?_ (show Orbit.expect μ β A * c ≤ _ from
    (mul_le_mul_of_nonneg_right (face_moment μ β K hb hl hp S) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add,← sub_eq_add_neg]))
  rw [Orbit.expect,Orbit.expect,div_mul_eq_mul_div,← integral_mul_const]
  apply div_le_div_of_nonneg_right _ (Rect.positive μ β l).le
  refine integral_mono_of_nonneg (ae_of_all _ fun U => mul_nonneg (Real.exp_pos _).le
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (hi.mul_const c) (ae_of_all _ fun U => ?_)
  exact (mul_le_mul_of_nonneg_left (hh U) (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _).symm

theorem sum_tail (hb : 0 ≤ β) (hl : ∀ a, Even (l a).val)
    (hp : Real.log (Rect.normalizer μ l (β/2)) - Real.log (Rect.normalizer μ l β) ≤
      K * Fintype.card (Rect.Site l)) (S : Finset (Seam.Face l)) (r : ℝ) :
    Orbit.expect μ β ({U : Rect.Configuration g l | r ≤ ∑ p ∈ S, Seam.observable p U}.indicator
      (fun _ => (1:ℝ))) ≤ Real.exp ((S.card:ℝ)*K - β/8*r) :=
  event_tail μ β K hb hl hp S r fun _ h => h

theorem face_tail (hb : 0 ≤ β) (hl : ∀ a, Even (l a).val)
    (hp : Real.log (Rect.normalizer μ l (β/2)) - Real.log (Rect.normalizer μ l β) ≤
      K * Fintype.card (Rect.Site l)) (δ : ℝ) (S : Finset (Seam.Face l)) :
    Orbit.expect μ β ((Chess.faceEvent δ S).indicator (fun _ => (1:ℝ))) ≤
      Real.exp (K - β / 8 * δ)^S.card := by
  rw [← Real.exp_nat_mul,show (S.card:ℝ) * (K - β / 8 * δ) =
    S.card * K - β / 8 * ((S.card:ℝ) * δ) by ring]
  refine event_tail μ β K hb hl hp S _ ?_
  intro U hU
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact sum_le_sum fun p hp => hU p hp

end Frost
