import ChessBoard
import BondDensity

/-! Uniform exponential moments for any set of distinct cells.
At a fixed positive threshold the bound per cell tends to zero. -/
noncomputable section
namespace Chess
open MeasureTheory Filter
open YangMills (GaugeGroup Directions)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

def high (β δ : ℝ) (x : Rect.Site l) (U : Rect.Configuration g l) :=
  Real.exp (β / 16 * (cell x U - δ))

theorem high_cont (g : GaugeGroup) (β δ : ℝ) (x : Rect.Site l) :
    Continuous (high (g:=g) β δ x) :=
  (continuous_const.mul ((cell_cont g x).sub continuous_const)).rexp

theorem high_face {β δ : ℝ} (hb : 0 ≤ β) (x : Rect.Site l) (d : Directions)
    (U : Rect.Configuration g l) (hu : δ ≤ Seam.observable (x,d) U) :
    1 ≤ high β δ x U :=
  Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr (hu.trans (face_le x d U))))

variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem moment (β δ : ℝ) (hl : ∀ a, Even (l a).val) (S : Finset (Rect.Site l)) :
    (∫ U, Real.exp (-β * Rect.wilsonEnergy U) * ∏ x ∈ S, high β δ x U ∂(Rect.prior g l μ))
      ≤ Rect.normalizer μ l β * Real.exp (price μ β l - β / 16 * δ)^S.card := by
  let s : Pattern l := fun x => decide (x ∈ S)
  have hs : count s = (S.card:ℝ) := by simp [count,s]
  have he (U : Rect.Configuration g l) : bill s U = ∑ x ∈ S, cell x U := by
    simp [bill,s]
  let c := Real.exp (-(S.card:ℝ) * (β / 16 * δ))
  have hp (U : Rect.Configuration g l) :
      (∏ x ∈ S, high β δ x U) = Real.exp (β / 16 * bill s U) * c := by
    unfold high c
    rw [← Real.exp_sum,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
      nsmul_eq_mul,he,← Real.exp_add]
    congr 1
    ring
  simp_rw [hp,← mul_assoc,integral_mul_const]
  refine (mul_le_mul_of_nonneg_right (tilted_bound μ β hl s) (Real.exp_pos _).le).trans_eq ?_
  rw [hs,mul_assoc,← Real.exp_nat_mul]
  rw [← Real.exp_add]
  congr 2
  ring

theorem joint_moment {q δ : ℝ} (hq : 0 < q) (hd : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ (l : Rect.Size), (∀ a, Even (l a).val) →
      ∀ S : Finset (Rect.Site l),
        Orbit.expect μ β (fun U => ∏ x ∈ S, high β δ x U) ≤ q^S.card := by
  filter_upwards [cheap μ hq hd] with β h l hl S
  rw [Orbit.expect,div_le_iff₀ (Rect.positive μ β l),mul_comm (q^S.card)]
  exact (moment μ β δ hl S).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le (h l) _) (Rect.positive μ β l).le)

theorem twin_moment {β δ q : ℝ} (hl : ∀ a, Even (l a).val)
    (hq : Real.exp (price μ β l - β / 16 * δ) ≤ q) (S : Finset (Rect.Site l)) :
    (∫ z, Bond.density β z * ∏ x ∈ S, high β δ x z.1 ∂(Bond.prior₂ g l μ)) ≤
      (Rect.normalizer μ l β)^2 * q^S.card := by
  let w := fun U : Rect.Configuration g l => Real.exp (-β * Rect.wilsonEnergy U)
  let f := fun U : Rect.Configuration g l => w U * ∏ x ∈ S, high β δ x U
  calc
    _ = ∫ z, f z.1 * w z.2 ∂(Bond.prior₂ g l μ) := by
      exact integral_congr_ae (ae_of_all _ fun z => mul_right_comm _ _ _)
    _ = (∫ U, f U ∂(Rect.prior g l μ)) * Rect.normalizer μ l β := integral_prod_mul f w
    _ ≤ Rect.normalizer μ l β * q^S.card * Rect.normalizer μ l β :=
      mul_le_mul_of_nonneg_right ((moment μ β δ hl S).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos _).le hq _) (Rect.positive μ β l).le))
        (Rect.positive μ β l).le
    _ = _ := by ring

end Chess
