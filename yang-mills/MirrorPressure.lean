import MirrorWilson
import MirrorOverlap

/-! A squared integral over one common weakening parameter bounds
the pressure test on the four oriented boxes. -/
noncomputable section
namespace Mirror
open MeasureTheory Seam
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut

theorem square_integral {q : ℝ → ℝ} (hc : Continuous q) (hn : ∀ s, 0 ≤ q s) :
    (∫ s in (0:ℝ)..1, Real.sqrt (q s))^2 ≤ ∫ s in (0:ℝ)..1, q s := by
  let I := ∫ s in (0:ℝ)..1, Real.sqrt (q s)
  have h₁ : Continuous (fun s => 2*I*Real.sqrt (q s)) := continuous_const.mul hc.sqrt
  have h₂ : Continuous (fun s => q s + I^2) := hc.add continuous_const
  have hh := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
    (fun s _ => by linarith only [sq_nonneg (Real.sqrt (q s) - I),Real.sq_sqrt (hn s)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,one_smul] at hh
  unfold I at hh
  linarith only [hh]

variable {g : GaugeGroup} {l : Rect.Size} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) {h : ℕ} [NeZero h]

omit [IsProbabilityMeasure μ] in
theorem budget_le (hl : (l timeAxis).val = 2*(2*h)*1) (s : ℝ) {D : ℝ}
    (hd : ∀ p : Face l, 0 < share 1 (firstCut h) p →
      (β * mass l h)^2 * matched μ β h s p ≤ D) : budget μ β l h s ≤ D := by
  have hh := NeZero.ne h
  have he : (∑ p : Face l, share 1 (firstCut h) p) = mass l h :=
    total 1 (by decide) hl (by omega : 2 ≤ 2*h) (firstCut h)
  have hm : 0 < mass l h := by
    have hc : 0 < Fintype.card (Rect.Site l) := Fintype.card_pos
    unfold mass
    positivity
  apply le_of_mul_le_mul_left _ hm
  calc
    _ = ∑ p : Face l, share 1 (firstCut h) p *
        ((β * mass l h)^2 * matched μ β h s p) := by
      unfold budget
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ ∑ p : Face l, share 1 (firstCut h) p * D := by
      apply Finset.sum_le_sum
      intro p _
      rcases (share_nonneg 1 (firstCut h) p).eq_or_lt with hz|hu
      · simp [← hz]
      exact mul_le_mul_of_nonneg_left (hd p hu) hu.le
    _ = mass l h * D := by rw [← Finset.sum_mul, he]

variable [μ.IsHaarMeasure]

theorem cost_le (hh : 2 ≤ h) (hl : (l timeAxis).val = 2*(2*h)*1) :
    cost μ β l h ≤ ∫ s in (0:ℝ)..1, budget μ β l h s :=
  square_integral (budget_cont μ β hh hl) (budget_nonneg μ β hh hl)

theorem loss_le (hh : 2 ≤ h) (i : Fin 4) {D : ℝ}
    (hd : cost μ β (box h i) h ≤ D) (hu : D < 2) :
    loss μ β h i ≤ 2*D/(2-D) := by
  have hl := Seam.length (h:=h) i
  have hp := reflected μ β hl
  unfold loss
  rw [log_corners μ β hl, bill_reflect β hh hl]
  refine log_path hp (base_cont g _ β) (fun _ => Real.exp_pos _)
    (bill_cont g _ β _) (local_bill β hh hl) (budget_cont μ β hh hl) ?_ hd hu
  intro s _
  have he := speed μ β hh hl s
  unfold connected at he
  rw [bill_reflect β hh hl] at he
  exact he

theorem pressure_bound (hh : 2 ≤ h) {D : ℝ}
    (hd : ∀ i, cost μ β (box h i) h ≤ D) (hu : D < 2) :
    Physical.drop μ β (2*h) ≤ 30 * (2*D/(2-D)) :=
  pressure μ β (by omega : 0 < h) (fun i => loss_le μ β hh i (hd i) hu)

def Small (h : ℕ) [NeZero h] : Prop :=
  ∀ i, cost μ β (box h i) h ≤ 1/30001

theorem test (hh : 2 ≤ h) (hs : Small μ β h) :
    Physical.drop μ β (2*h) ≤ 1/1000 :=
  (pressure_bound μ β hh hs (by norm_num)).trans (by norm_num)

end Mirror
