import BondMasks
import BondWitness

/-! The signed mask average contracts the L¹ norm. Every finite sum of
cut-invariant functions lies in its kernel, so the projected Wilson density
gives a lower bound on the error of every such sum. -/
noncomputable section
namespace Bond
open MeasureTheory Slice
open YangMills (GaugeGroup)
open scoped Classical WilsonCut

section
variable {E X : Type} [Fintype E] (A B : E → Prop)

private theorem project_difference (d u : Pair E X → ℝ) (z : Pair E X) :
    project A B (fun x => d x - u x) z = project A B d z - project A B u z := by
  unfold project
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => sub_sub_sub_comm _ _ _ _

private theorem project_total {I : Type} [Fintype I] (u : I → Pair E X → ℝ) (z : Pair E X) :
    project A B (fun x => ∑ j, u j x) z = ∑ j, project A B (u j) z := by
  unfold project
  simp_rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_div, Finset.sum_comm]

end

variable {g : GaugeGroup} {l : Rect.Size} (μ : Measure g.image) [IsProbabilityMeasure μ]

private abbrev masks (E : Type) [Fintype E] : Fintype (Mask E) := inferInstance

theorem contract (A B : Rect.Edge l → Prop) {d : Twins g l → ℝ} (hd : Continuous d) :
    (∫ z, |project A B d z| ∂prior₂ g l μ) ≤ ∫ z, |d z| ∂prior₂ g l μ := by
  -- Use the same finite mask enumeration as the generic definition of project.
  let _ : Fintype (Mask (Rect.Edge l)) := masks (Rect.Edge l)
  let ν := prior₂ g l μ
  let M := 2 * (Fintype.card (Mask (Rect.Edge l)) : ℝ)
  have hp : 0 < M := by unfold M; positivity
  have he (P : Rect.Edge l → Prop) :
      (∫ z, |d (flipAt P z)| ∂ν) = ∫ z, |d z| ∂ν := by
    have hm : MeasurePreserving (flipAt P) ν ν := flip_mp μ P
    have hx := integral_map (μ:=ν) hm.measurable.aemeasurable hd.abs.aestronglyMeasurable
    rw [hm.map_eq] at hx
    exact hx.symm
  have hi (P : Rect.Edge l → Prop) : Integrable (fun z => |d (flipAt P z)|) ν :=
    compact_int (hd.comp (flip_cont P)).abs
  let term (s : Mask (Rect.Edge l)) (z : Twins g l) :=
    |d (flipAt (bulk A B s) z)| + |d (flipAt (full A B s) z)|
  have ht (s) (_ : s ∈ Finset.univ) : Integrable (term s) ν :=
    (hi (bulk A B s)).add (hi (full A B s))
  have ha (s) : (∫ z, term s z ∂ν) = (∫ z, |d z| ∂ν) + (∫ z, |d z| ∂ν) := by
    unfold term
    rw [integral_add (hi _) (hi _), he, he]
  calc
    _ ≤ ∫ z, (∑ s, term s z) / M ∂ν := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        ((integrable_finsetSum _ ht).div_const M)
      refine ae_of_all _ fun z => ?_
      change |project A B d z| ≤ (∑ i, term i z) / M
      rw [project, abs_div, abs_of_pos hp]
      apply div_le_div_of_nonneg_right _ hp.le
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      exact abs_sub _ _
    _ = _ := by
      rw [integral_div, integral_finsetSum _ ht]
      simp_rw [ha]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_iff hp.ne']
      unfold M ν
      ring

theorem optimal (β : ℝ) (h : ℕ+) {I : Type} [Fintype I] {u : I → Twins g l → ℝ}
    (hu : ∀ j, Piecewise h (u j)) :
    (∫ z, |project (level (3*h.val)) (level h.val) (density β) z| ∂prior₂ g l μ) /
      (Rect.normalizer μ l β)^2 ≤ error μ β (fun z => ∑ j, u j z) := by
  let A : Rect.Edge l → Prop := level (3*h.val)
  let B : Rect.Edge l → Prop := level h.val
  have hz (z) : project A B (fun x => ∑ j, u j x) z = 0 := by
    rw [project_total]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨_,P,⟨ha,hb⟩,hi⟩ := hu j
    exact project_zero A B _ P ha hb hi z
  have hc : Continuous (fun z => density β z - ∑ j, u j z) :=
    (density_cont g l β).sub (continuous_finsetSum _ (fun j _ => (hu j).1))
  have ht := contract μ A B hc
  simp_rw [project_difference, hz, sub_zero] at ht
  exact div_le_div_of_nonneg_right ht (sq_nonneg _)

end Bond
