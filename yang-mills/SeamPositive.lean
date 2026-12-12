import RectBridge
import SeamPair

/-! The Wilson transfer is strictly positive at every pair of boundary
configurations. Replacing one transfer by the constant one preserves positivity
of the cyclic integral, even when there are no remaining Wilson factors. -/

noncomputable section
namespace Seam
open Thermal MeasureTheory
open scoped WilsonCut ComplexOrder

section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

omit [TopologicalSpace.MetrizableSpace X] in
private lemma average_pos {f : X → ℂ} (hc : Continuous f) (hf : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  have he : f = (fun x => ((f x).re : ℂ)) :=
    funext fun x => Complex.eq_re_of_ofReal_le (r := 0) (by simpa using (hf x).le)
  have hr (x) : 0 < (f x).re := (Complex.pos_iff.mp (hf x)).1
  rw [he, integral_complex_ofReal, Complex.zero_lt_real]
  rw [integral_pos_iff_support_of_nonneg (fun x => (hr x).le)
    ((Complex.continuous_re.comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp [Function.support, (hr _).ne']

private lemma strip_strict (w : Triple X) (hw : ∀ p, 0 < w p) (x y : X) :
    0 < strip μ w 1 (x,y) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let F (p : X × X × X) := star (w (p.1,x,p.2.1)) * w (p.1,y,p.2.2)
  have hc : Continuous F := by unfold F; fun_prop
  have he : strip μ w 1 (x,y) = ∫ p, F p ∂μ.prod (μ.prod μ) := by
    rw [strip_apply, integral_prod F (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [integral_prod (μ := μ) (ν := μ) (fun p => F (t,p))
      ((hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    simp only [F, ContinuousMap.one_apply, mul_one]
  rw [he]
  apply average_pos _ hc
  intro p
  have hw' (z) := Complex.pos_iff.mp (hw z)
  simp only [F, Complex.star_def, Complex.pos_iff, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, ← (hw' _).2, neg_zero, zero_mul, mul_zero,
    sub_zero, add_zero]
  exact ⟨mul_pos (hw' _).1 (hw' _).1, trivial⟩

private lemma opened_strict (K : Kernel X) (hK : ∀ x y, 0 < K (x,y)) (n : ℕ) :
    0 < opened μ K n := by
  let ls := List.replicate (n-1) K ++ [(1 : Kernel X)]
  let H := n-1+1
  have hi : NeZero H := ⟨by unfold H; omega⟩
  have hl : ls.length = H := by simp [ls, H]
  let A (i : Fin H) := ls[i.val]'(by omega)
  have hp (i : Fin H) (x y : X) : 0 < A i (x,y) := by
    have hm : A i ∈ ls := List.getElem_mem _
    simp only [ls, List.mem_append, List.mem_replicate, List.mem_singleton] at hm
    rcases hm with ⟨_, he⟩ | he
    · rw [he]
      exact hK _ _
    rw [he, ContinuousMap.one_apply]
    exact Complex.pos_iff.mpr ⟨by norm_num, rfl⟩
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let G (u : Fin H → X) := ∏ i : Fin H, A i (u i, u (i+1))
  have hc : Continuous G := continuous_finsetProd _ fun i _ =>
    (A i).continuous.comp ((continuous_apply i).prodMk (continuous_apply (i+1)))
  change 0 < loop μ id ls
  rw [cycle_integral μ ls hl]
  refine (Complex.pos_iff.mp (average_pos (Measure.pi fun _ => μ) hc ?_)).1
  intro u
  have he (i : Fin H) : A i (u i, u (i+1)) = ((A i (u i, u (i+1))).re : ℂ) :=
    Complex.eq_re_of_ofReal_le (r := 0) (by simpa using (hp i (u i) (u (i+1))).le)
  unfold G
  conv_rhs => arg 2; ext i; rw [he i]
  rw [← Complex.ofReal_prod, Complex.zero_lt_real]
  exact Finset.prod_pos fun i _ => (Complex.pos_iff.mp (hp i _ _)).1

end
variable {g : YangMills.GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
  (β : ℝ) (d : ℕ+) (l : Rect.Size)

theorem axis_strict (x y : Rect.Configuration g l) :
    0 < Rect.axisKernel μ β d l (x,y) :=
  strip_strict _ _ (fun _ => Complex.zero_lt_real.mpr (Real.exp_pos _)) x y

theorem axis_nonzero (x y : Rect.Configuration g l) :
    Rect.axisKernel μ β d l (x,y) ≠ 0 :=
  (axis_strict μ β d l x y).ne'

theorem opened_pos (n : ℕ) :
    0 < opened (Rect.prior g l μ) (Rect.axisKernel μ β d l) n :=
  opened_strict _ _ (axis_strict μ β d l) n

end Seam
