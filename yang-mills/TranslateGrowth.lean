import Mathlib
import YangMills.Wightman

/-! Polynomial translation bounds in the Schwartz topology.
A first derivative estimate on a ball gives continuity in each seminorm. -/

noncomputable section
namespace StressGap
open YangMills Filter Metric SchwartzMap
open scoped Topology ContDiff SchwartzMap

theorem translate_onTests {H : HilbertSpace} {L : FieldLabels}
    (P : PoincareAction H L) (f : YangMills.TestFunction) (y : Spacetime) :
    P.onTests (P.pureTranslation y) f = SchwartzMap.compSubConstCLM ℂ y f := by
  ext x
  rw [P.pullback, (P.translationCoordinates y).1, (P.translationCoordinates y).2, inv_one]
  rfl

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def coeff (f : 𝓢(E, ℂ)) (m : ℕ × ℕ) : ℝ :=
  2 ^ m.1 * ((Finset.Iic m).sup (schwartzSeminormFamily ℂ E ℂ)) f

private lemma coeff_nonneg (f : 𝓢(E, ℂ)) (m : ℕ × ℕ) : 0 ≤ coeff f m :=
  mul_nonneg (by positivity) (apply_nonneg _ _)

private lemma weight_shift (f : 𝓢(E, ℂ)) {m : ℕ × ℕ} {k n : ℕ}
    (hk : k ≤ m.1) (hn : n ≤ m.2) {x z : E} {R : ℝ} (hz : dist z x ≤ R) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f z‖ ≤ coeff f m * (1 + R)^m.1 := by
  have hr := (dist_nonneg (x := z) (y := x)).trans hz
  have ht := dist_triangle x z 0
  rw [dist_zero_right, dist_zero_right, dist_comm x] at ht
  have hx : ‖x‖ ≤ (1 + ‖z‖) * (1 + R) := by
    nlinarith [mul_nonneg (norm_nonneg z) hr]
  calc
    _ ≤ ((1 + ‖z‖) * (1 + R)) ^ k * ‖iteratedFDeriv ℝ n f z‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx k) (norm_nonneg _)
    _ = ((1 + ‖z‖)^k * ‖iteratedFDeriv ℝ n f z‖) * (1 + R)^k := by
      rw [mul_pow, mul_right_comm]
    _ ≤ _ := mul_le_mul (one_add_le_sup_seminorm_apply (𝕜 := ℂ) hk hn f z)
      (pow_le_pow_right₀ (le_add_of_nonneg_right hr) hk) (by positivity) (coeff_nonneg f m)

private lemma shifted_deriv (f : 𝓢(E, ℂ)) (n : ℕ) (y x : E) :
    iteratedFDeriv ℝ n (SchwartzMap.compSubConstCLM ℂ y f) x =
      iteratedFDeriv ℝ n f (x-y) :=
  iteratedFDeriv_comp_sub (f := f) n y x

omit [NormedSpace ℝ E] in
private lemma shifted_dist (x y : E) : dist (x-y) x = ‖y‖ := by
  rw [dist_comm, dist_eq_norm, sub_sub_cancel]

private lemma seminorm_delta (f : 𝓢(E, ℂ)) (k n : ℕ) {y w : E}
    {R : ℝ} (hy : ‖y‖ ≤ R) (hw : ‖w‖ ≤ R) :
    SchwartzMap.seminorm ℂ k n (SchwartzMap.compSubConstCLM ℂ y f -
      SchwartzMap.compSubConstCLM ℂ w f) ≤ coeff f (k,n+1) * (1+R)^k * ‖y-w‖ := by
  have hR := (norm_nonneg y).trans hy
  have hc := coeff_nonneg f (k,n+1)
  apply SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity)
  intro x
  let g := iteratedFDeriv ℝ n f
  have hg : Differentiable ℝ g :=
    (f.smooth (n+1)).differentiable_iteratedFDeriv (by norm_cast; omega)
  rcases (show 0 ≤ ‖x‖ ^ k by positivity).eq_or_lt with hx | hx
  · rw [← hx, zero_mul]
    positivity
  have bound (z : E) (hz : z ∈ closedBall x R) :
      ‖fderiv ℝ g z‖ ≤ (coeff f (k,n+1) * (1+R)^k) / ‖x‖^k := by
    unfold g
    rw [le_div_iff₀ hx, mul_comm, norm_fderiv_iteratedFDeriv]
    exact weight_shift f (m := (k,n+1)) le_rfl le_rfl (mem_closedBall.mp hz)
  have hmem (a : E) (ha : ‖a‖ ≤ R) : x-a ∈ closedBall x R :=
    mem_closedBall.mpr ((shifted_dist x a).le.trans ha)
  have he := (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg z) bound (hmem w hw) (hmem y hy)
  change ‖x‖^k * ‖iteratedFDeriv ℝ n
    (⇑(SchwartzMap.compSubConstCLM ℂ y f) - ⇑(SchwartzMap.compSubConstCLM ℂ w f)) x‖ ≤ _
  rw [iteratedFDeriv_sub (SchwartzMap.smooth _ n) (SchwartzMap.smooth _ n), Pi.sub_apply,
    shifted_deriv, shifted_deriv]
  rw [sub_sub_sub_cancel_left, norm_sub_rev w y, div_mul_eq_mul_div,
    le_div_iff₀ hx, mul_comm] at he
  exact he

/-- Translation is continuous in the full Schwartz topology. -/
theorem translate_continuous_schwartz (f : 𝓢(E, ℂ)) :
    Continuous (fun y : E => SchwartzMap.compSubConstCLM ℂ y f) := by
  rw [continuous_iff_continuousAt]
  intro w
  rw [ContinuousAt, (schwartz_withSeminorms ℂ E ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  let R := ‖w‖ + 1
  have hw : ‖w‖ < R := lt_add_one _
  let L := coeff f (k,n+1) * (1+R)^k
  have hsmall : ∀ᶠ y in 𝓝 w, L * ‖y-w‖ < ε :=
    (show Continuous (fun y : E => L * ‖y-w‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [hsmall, continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with y hs hy
  exact (seminorm_delta f k n hy.le hw.le).trans_lt hs

end

theorem translate_continuous (f : YangMills.TestFunction) :
    Continuous (fun y : Spacetime => SchwartzMap.compSubConstCLM ℂ y f) :=
  translate_continuous_schwartz f

/-- Any continuous linear image of a translated Schwartz function has at most
polynomial norm growth. The exponent depends only on the continuous map. -/
theorem translate_growth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (S : YangMills.TestFunction →L[ℂ] V) (f : YangMills.TestFunction) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ y : Spacetime,
      ‖S (SchwartzMap.compSubConstCLM ℂ y f)‖ ≤ C * (1 + ‖y‖)^d := by
  obtain ⟨s, c, _, hc⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ Spacetime ℂ) ((normSeminorm ℂ V).comp S.toLinearMap)
    S.continuous.norm
  let m := s.sup id
  have hc0 := coeff_nonneg f m
  refine ⟨c * coeff f m + 1, m.1, by positivity, ?_⟩
  intro y
  have hs : s.sup (schwartzSeminormFamily ℂ Spacetime ℂ) (SchwartzMap.compSubConstCLM ℂ y f) ≤
      coeff f m * (1 + ‖y‖)^m.1 := by
    refine Seminorm.finset_sup_apply_le (by positivity) ?_
    rintro ⟨k,n⟩ hi
    have hm : (k,n) ≤ m := Finset.le_sup (f := id) hi
    apply SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity)
    intro x
    rw [shifted_deriv]
    exact weight_shift f hm.1 hm.2 (shifted_dist x y).le
  refine (Seminorm.le_def.mp hc _).trans ((mul_le_mul_of_nonneg_left hs c.coe_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (by positivity)

end StressGap
