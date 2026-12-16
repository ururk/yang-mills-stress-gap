import ChessProduct
import ChessBad
import ChessDecode
import ChessLimit

/-! The optimal normalized L¹ error tends to one uniformly over all
sizes and orientations. This rules out the signed exchange criterion
for any Wilson family satisfying the prescribed running law. -/
noncomputable section
namespace Chess
open MeasureTheory Slice Filter YangMills YangMills.Wilson
open scoped Classical WilsonCut

variable {g : GaugeGroup}

theorem exponential (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hg : g.IsSimple) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ (h : ℕ+) (i : Fin 4),
      1 - 2 * ε^(2*h.val) ≤ Bond.cost μ β h i := by
  obtain ⟨q,hq,hbad⟩ := bad Label he
  obtain ⟨k,hk,hm⟩ := rare μ hg hq
  filter_upwards [cheap μ hq (one_div_pos.mpr hk),eventually_ge_atTop (0:ℝ)] with β hp hb h i
  have hn : 1 ≤ 2*h.val := Nat.mul_pos (by decide) h.property
  obtain ⟨R,hR,hr,hv⟩ := contours (2*h.val) hn
  obtain ⟨F,hc,hf,he',hcover⟩ := hbad hn (Bond.prior₂ g (shape h i) μ)
    (Bond.density_cont g (shape h i) β)
    (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (Bond.density_integral μ β (shape h i)) hR hr (score h i β k)
    (score_cont h i β k g) (score_nonneg h i β k) (score_moment μ h i hq (hp _) hm)
  have hd := decode μ β h hc hf (fun P hu z => hcover z _ (cover h i β k hb hk R hv P hu z))
  rw [Bond.cost,le_div_iff₀ (sq_pos_of_pos (Rect.positive μ β _))]
  exact le_trans (by linarith only [he']) hd

theorem obstruction (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hg : g.IsSimple) : Lower μ := by
  intro ε he
  have hm := lt_min zero_lt_one (half_pos he)
  filter_upwards [exponential μ hg hm] with β hβ h i
  have hn : 1 ≤ 2*h.val := Nat.mul_pos (by decide) h.property
  have hw := pow_le_pow_of_le_one hm.le (min_le_left _ _) hn
  rw [pow_one] at hw
  exact le_trans (by linarith only [hw,min_le_right (1:ℝ) (ε/2)]) (hβ h i)

theorem signed_limit (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hg : g.IsSimple) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ (h : ℕ+) (i : Fin 4)
      {I : Type} [Fintype I] {u : I → Bond.Twins g (shape h i) → ℝ},
      (∀ j, Bond.Piecewise h (u j)) → 1 - ε ≤ Bond.error μ β (fun z => ∑ j, u j z) :=
  signed (obstruction μ hg) he

theorem impossible {B : Maxwell.Reference g} {C : WilsonFamily g}
    (hg : g.IsSimple) (W : WilsonData B C) : ¬ Bond.Test C ∧ ¬ Bond.Window C := by
  let _ := C.probability
  let _ := C.invariantHaar
  have hl := obstruction C.haar hg
  exact ⟨no_test W hl,no_window W hl⟩

end Chess
