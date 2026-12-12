import OrbitCooling

/-! At large bare coupling the per-site log partition cost is bounded
below by a positive multiple of log β. All rectangular boxes with side
lengths at least two share one threshold. -/
noncomputable section
namespace Orbit
open YangMills (GaugeGroup)
open MeasureTheory Filter
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]

theorem log_nonpos (l : Rect.Size) {β : ℝ} (hb : 0 ≤ β) :
    Real.log (Rect.normalizer μ l β) ≤ 0 := by
  apply Real.log_nonpos (Rect.positive μ β l).le
  calc
    _ ≤ ∫ _ : Rect.Configuration g l, (1:ℝ) ∂(Rect.prior g l μ) := by
      unfold Rect.normalizer
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (integrable_const _) (ae_of_all _ fun U => ?_)
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb)
        (wilson_nonneg U))
    _ = 1 := by simp

variable [μ.IsHaarMeasure]

theorem dyadic_cost (hg : g.IsSimple) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, ∀ β : ℝ, B ≤ β → ∀ l : Rect.Size,
      (∀ i, 2 ≤ (l i).val) → ((n:ℝ)/(2*Mirror.factor)) * Fintype.card (Rect.Site l) ≤
        -Real.log (Rect.normalizer μ l (2^n*β)) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and (Mirror.bulk μ hg))
  have h₁ := (hB B le_rfl).1
  refine ⟨B,h₁,?_⟩
  intro n
  induction n with
  | zero =>
    intro β hb l _
    simpa using neg_nonneg.mpr (log_nonpos μ l (zero_le_one.trans (h₁.trans hb)))
  | succ n ih =>
    intro β hb l hl
    have hd : B ≤ 2*β := by linarith only [h₁,hb]
    rw [pow_succ, mul_assoc (2^n : ℝ) 2 β]
    calc
      _ = (1/2)*((Fintype.card (Rect.Site l):ℝ) / Mirror.factor) +
          ((n:ℝ)/(2*Mirror.factor)) * Fintype.card (Rect.Site l) := by
        push_cast
        ring
      _ ≤ _ := by
        have h := (hB (2^n*(2*β)) (hd.trans (le_mul_of_one_le_left
          (zero_le_one.trans (h₁.trans hd)) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))))).2
        have he := h l hl (1/2) (by norm_num)
        rw [show 2^n*(2*β) - 1/2*(2^n*(2*β)) = 2^n*β by ring] at he
        have hprev := ih β hb l hl
        linarith only [he,hprev]

theorem flat_cost (hg : g.IsSimple) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ β : ℝ in atTop, ∀ l : Rect.Size, (∀ i, 2 ≤ (l i).val) →
      a * Real.log β * Fintype.card (Rect.Site l) ≤ -Real.log (Rect.normalizer μ l β) := by
  obtain ⟨B,hB,hcost⟩ := dyadic_cost μ hg
  have hp := zero_lt_one.trans_le hB
  have hf := Mirror.factor_pos
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨1/(4*Mirror.factor*Real.log 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop B,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*(Real.log B + Real.log 2)))]
    with β hb hh l hside
  have hβ := hp.trans_le hb
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hp).mpr hb)
    (by norm_num : (1:ℝ) < 2)
  have he : B ≤ β / 2^n := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ hp).mp hn
  have hr := hcost n (β / 2^n) he l hside
  rw [mul_div_cancel₀ _ (by positivity)] at hr
  have hv := Real.log_le_log (div_pos hβ hp) hn'.le
  rw [Real.log_div hβ.ne' hp.ne', Real.log_pow, Nat.cast_succ] at hv
  have hlog : Real.log β ≤ 2 * n * Real.log 2 := by linarith only [hv,hh]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hr
  field_simp
  linarith only [hlog]

end Orbit
