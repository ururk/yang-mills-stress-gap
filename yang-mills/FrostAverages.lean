import FrostBase
import BalanceSurface
import BondMean

/-! Expectations of normalized products under the Wilson law. -/
noncomputable section
namespace Frost
open MeasureTheory Slice
open YangMills (GaugeGroup)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size} (μ : Measure g.image) [IsProbabilityMeasure μ]
  (β : ℝ)

theorem expect_add {F G : Rect.Configuration g l → ℝ}
    (hf : Continuous F) (hg : Continuous G) :
    Orbit.expect μ β (fun U => F U + G U) = Orbit.expect μ β F + Orbit.expect μ β G := by
  have h := Seam.base_cont g l β
  unfold Orbit.expect
  simp_rw [mul_add]
  have hi (A : Rect.Configuration g l → ℝ) (hc : Continuous A) :
      Integrable (fun U => Real.exp (-β * Rect.wilsonEnergy U) * A U) (Rect.prior g l μ) :=
    compact_int (h.mul hc)
  rw [integral_add (hi F hf) (hi G hg),add_div]

theorem expect_const (l : Rect.Size) (a : ℝ) :
    Orbit.expect μ β (fun _ : Rect.Configuration g l => a) = a := by
  rw [Orbit.expect,integral_mul_const,div_eq_iff (Rect.positive μ β l).ne']
  exact mul_comm _ _

omit [IsProbabilityMeasure μ] in
theorem expect_scale (a : ℝ) (F : Rect.Configuration g l → ℝ) :
    Orbit.expect μ β (fun U => a * F U) = a * Orbit.expect μ β F := by
  unfold Orbit.expect
  simp_rw [mul_left_comm _ a,integral_const_mul,mul_div_assoc]

theorem expect_sum {I : Type} (s : Finset I) (F : I → Rect.Configuration g l → ℝ)
    (hc : ∀ i, Continuous (F i)) :
    Orbit.expect μ β (fun U => ∑ i ∈ s, F i U) = ∑ i ∈ s, Orbit.expect μ β (F i) := by
  unfold Orbit.expect
  simp_rw [Finset.mul_sum]
  have hi (i : I) (_ : i ∈ s) :
      Integrable (fun U => Real.exp (-β * Rect.wilsonEnergy U) * F i U) (Rect.prior g l μ) :=
    compact_int ((Seam.base_cont g l β).mul (hc i))
  rw [integral_finsetSum _ hi, Finset.sum_div]

theorem translate (v : Rect.Site l) (F : Rect.Configuration g l → ℝ) (hc : Continuous F) :
    Orbit.expect μ β (fun U => F (Mirror.shift v U)) = Orbit.expect μ β F := by
  have mp : MeasurePreserving (Mirror.shift v) (Rect.prior g l μ) (Rect.prior g l μ) :=
    Mirror.translate_mp μ v
  have hi : Continuous (fun U => Real.exp (-β * Rect.wilsonEnergy U) * F U) :=
    (Seam.base_cont g l β).mul hc
  have hm := integral_map (μ:=Rect.prior g l μ) mp.measurable.aemeasurable
    hi.aestronglyMeasurable
  rw [mp.map_eq] at hm
  simp only [Chess.shift_energy] at hm
  exact congrArg (· / Rect.normalizer μ l β) hm.symm

theorem average_log {F : Rect.Configuration g l → ℝ} (hc : Continuous F)
    (hp : ∀ U, 0 < F U) {n : ℕ} (b : Fin n → Rect.Site l) :
    Orbit.expect μ β (fun U => Real.log (∏ j, F (Mirror.shift (b j) U))) =
      n * Orbit.expect μ β (fun U => Real.log (F U)) := by
  have h := hc.log fun U => (hp U).ne'
  simp_rw [Real.log_prod (fun _ _ => (hp _).ne')]
  rw [expect_sum μ β _ (fun j U => Real.log (F (Mirror.shift (b j) U)))
    (fun j => h.comp (continuous_pi fun e => continuous_apply (e.1+b j,e.2)))]
  simp only [translate μ β _ _ h, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def test (S : Finset (Seam.Face l)) (U : Rect.Configuration g l) :=
  (∏ p ∈ S, Real.exp (-(β/2) * Seam.observable p U)) / z μ (β/2)^S.card

omit [IsProbabilityMeasure μ] in
theorem test_cont (S : Finset (Seam.Face l)) : Continuous (test μ β S) :=
  (continuous_finsetProd _ fun p _ =>
    (continuous_const.mul (Seam.observable_cont g p)).rexp).div_const _

theorem test_pos (S : Finset (Seam.Face l)) (U : Rect.Configuration g l) :
    0 < test μ β S U :=
  div_pos (Finset.prod_pos fun _ _ => Real.exp_pos _) (pow_pos (z_pos μ _) _)

theorem test_mean (hb : 0 ≤ β) (S : Finset (Seam.Face l)) :
    S.card * (-Real.log (z μ (β/2)) - β/2 * Orbit.density μ l β) ≤
      Orbit.expect μ β (fun U => Real.log (test μ β S U)) := by
  have hj (p : Seam.Face l) :
      Orbit.expect μ β (Seam.observable p) ≤ Orbit.density μ l β := by
    rw [Orbit.expect,div_le_iff₀ (Rect.positive μ β l),mul_comm]
    exact Bond.single_mean μ β p
  have hs : (∑ p ∈ S, Orbit.expect μ β (Seam.observable p)) ≤
      S.card * Orbit.density μ l β := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=S) (fun p _ => hj p)
  have h (U : Rect.Configuration g l) :
      Real.log (test μ β S U) = -(β/2) * (∑ p ∈ S, Seam.observable p U) +
        -(S.card * Real.log (z μ (β/2))) := by
    unfold test
    rw [← Real.exp_sum,← Finset.mul_sum,Real.log_div (Real.exp_pos _).ne'
      (pow_pos (z_pos μ _) _).ne',Real.log_exp,Real.log_pow,sub_eq_add_neg]
  have hc : Continuous (fun U : Rect.Configuration g l => ∑ p ∈ S, Seam.observable p U) :=
    continuous_finsetSum _ fun p _ => Seam.observable_cont g p
  simp_rw [h]
  have hw : Continuous (fun U : Rect.Configuration g l => -(β/2) * ∑ p ∈ S, Seam.observable p U) :=
    continuous_const.mul hc
  rw [expect_add μ β hw continuous_const,expect_const,expect_scale,
    expect_sum μ β _ Seam.observable (Seam.observable_cont g)]
  linarith only [mul_le_mul_of_nonneg_left hs hb]

end Frost
