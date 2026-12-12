import BondDensity
import BondHaar
import OrbitRunning
import MirrorHaar
import MirrorLinks

/-! Translation invariance controls every orientation of an individual
face by the total Wilson energy per site. -/
noncomputable section
namespace Bond
open MeasureTheory
open YangMills (GaugeGroup Directions)
open scoped WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

private theorem translate_base (β : ℝ) (b : Rect.Site l) (U : Rect.Configuration g l) :
    Seam.base β (Mirror.shift b U) = Seam.base β U := by
  have he : Rect.wilsonEnergy (Mirror.shift b U) = Rect.wilsonEnergy U := by
    unfold Rect.wilsonEnergy
    refine Fintype.sum_equiv ((Equiv.addRight b).prodCongr (Equiv.refl Directions)) _ _ ?_
    rintro ⟨x,a⟩
    exact Rect.face_translate U x b a
  simp only [Seam.base, he]

variable (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)

private theorem translate_face (x y : Rect.Site l) (d : Directions) :
    (∫ U, Seam.base β U * Seam.observable (x,d) U ∂(Rect.prior g l μ)) =
      ∫ U, Seam.base β U * Seam.observable (y,d) U ∂(Rect.prior g l μ) := by
  have hm : MeasurePreserving (Mirror.shift (y-x)) (Rect.prior g l μ) (Rect.prior g l μ) :=
    Mirror.translate_mp μ _
  have hc := (Seam.base_cont g l β).mul (Seam.observable_cont g (x,d))
  have he := integral_map (μ:=Rect.prior g l μ) hm.measurable.aemeasurable
    hc.aestronglyMeasurable
  rw [hm.map_eq] at he
  refine he.trans (integral_congr_ae (ae_of_all _ fun U => ?_))
  change Seam.base β (Mirror.shift (y-x) U) * Rect.face (fun e => U (e.1+(y-x),e.2)) (x,d) = _
  rw [translate_base, Rect.face_translate, add_sub_cancel]
  rfl

theorem single_mean (p : Face l) :
    (∫ U, Seam.base β U * Seam.observable p U ∂(Rect.prior g l μ)) ≤
      Rect.normalizer μ l β * Orbit.density μ l β := by
  let ν := Rect.prior g l μ
  let F (x : Rect.Site l) (U : Rect.Configuration g l) := Seam.base β U * Seam.observable (x,p.2) U
  let A := ∫ U, Seam.base β U * Seam.observable p U ∂ν
  let B := ∫ U, Seam.base β U * Rect.wilsonEnergy U ∂ν
  have hi (x) : Integrable (F x) ν :=
    Slice.compact_int ((Seam.base_cont g l β).mul (Seam.observable_cont g (x,p.2)))
  have hs (U : Rect.Configuration g l) : (∑ x, F x U) ≤ Seam.base β U * Rect.wilsonEnergy U := by
    unfold F
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    change _ ≤ ∑ q : Face l, Seam.observable q U
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => ?_
    exact Finset.single_le_sum (f:=fun d => Seam.observable (x,d) U)
      (fun d _ => Mirror.face_nonneg _ _) (Finset.mem_univ p.2)
  have ht : (Fintype.card (Rect.Site l):ℝ) * A ≤ B := by
    calc
      _ = ∑ _ : Rect.Site l, A := by simp
      _ = ∑ x, ∫ U, F x U ∂ν := Finset.sum_congr rfl fun x _ =>
        translate_face μ β p.1 x p.2
      _ = ∫ U, ∑ x, F x U ∂ν := (integral_finsetSum _ (fun x _ => hi x)).symm
      _ ≤ _ := integral_mono (integrable_finsetSum _ (fun x _ => hi x))
        (Slice.compact_int ((Seam.base_cont g l β).mul (Rect.continuous_energy g l))) hs
  have hv : 0 < (Fintype.card (Rect.Site l):ℝ) := by
    exact_mod_cast (Fintype.card_pos (α:=Rect.Site l))
  have hz := Rect.positive μ β l
  change A ≤ Rect.normalizer μ l β * (B / Rect.normalizer μ l β / Fintype.card (Rect.Site l))
  rw [← mul_div_assoc, mul_div_cancel₀ _ hz.ne', le_div_iff₀ hv, mul_comm A]
  exact ht

theorem mean_face (p : Face l) :
    (∫ z, density β z * Seam.observable p z.1 ∂(Rect.prior g l μ).prod (Rect.prior g l μ)) ≤
      (Rect.normalizer μ l β)^2 * Orbit.density μ l β := by
  let W := Seam.base (g:=g) (l:=l) β
  let F (U : Rect.Configuration g l) := W U * Seam.observable p U
  let ν := Rect.prior g l μ
  calc
    _ = ∫ z : Twins g l, F z.1 * W z.2 ∂ν.prod ν :=
      integral_congr_ae (ae_of_all _ fun _ => mul_right_comm _ _ _)
    _ = (∫ U, F U ∂ν) * Rect.normalizer μ l β := integral_prod_mul F W
    _ ≤ (Rect.normalizer μ l β * Orbit.density μ l β) * Rect.normalizer μ l β :=
      mul_le_mul_of_nonneg_right (single_mean μ β p) (Rect.positive μ β l).le
    _ = _ := by ring

end Bond
