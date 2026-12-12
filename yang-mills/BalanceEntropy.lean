import SliceRows
import OrbitCutoff
import MirrorBase
import MirrorHaar

/-! A variational bound using a product of translated trial densities.
Only their product needs normalization, under the reference measure. -/
noncomputable section
namespace Balance
open MeasureTheory Slice
open YangMills (GaugeGroup Directions)
open scoped WilsonCut

theorem entropy_test {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * Real.log q ≤ p * Real.log p + q - p := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hh
  have hm := mul_le_mul_of_nonneg_left hh hp.le
  rw [mul_sub p (q / p), mul_div_cancel₀ _ hp.ne'] at hm
  linarith only [hm]

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

theorem trial {E Q : X → ℝ} (hE : Continuous E) (hQ : Continuous Q)
    (hp : ∀ x, 0 < Q x) (hn : (∫ x, Q x ∂ν) = 1) (β : ℝ) :
    let W := fun x => Real.exp (-β * E x)
    let Z := ∫ x, W x ∂ν
    (∫ x, W x * Real.log (Q x) ∂ν) / Z + β * ((∫ x, W x * E x ∂ν) / Z) ≤
      -Real.log Z := by
  intro W Z
  have hw : Continuous W := (continuous_const.mul hE).rexp
  have iw : Integrable W ν := compact_int hw
  have hz : 0 < Z := by
    unfold Z
    rw [integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) iw]
    simp [Function.support, (Real.exp_pos _).ne']
  have ih : Integrable (fun x => W x * Real.log (Q x)) ν :=
    compact_int (hw.mul (hQ.log fun x => (hp x).ne'))
  have ie : Integrable (fun x => W x * E x) ν := compact_int (hw.mul hE)
  have iq : Integrable Q ν := compact_int hQ
  have he (x : X) : W x * Real.log (Q x) + β * (W x * E x) ≤
      (-Real.log Z - 1) * W x + Z * Q x := by
    have ht := entropy_test (show 0 < W x from Real.exp_pos _) (mul_pos hz (hp x))
    rw [Real.log_mul hz.ne' (hp x).ne', show Real.log (W x) = -β * E x from
      Real.log_exp _] at ht
    linarith only [ht]
  have hm := integral_mono (ih.add (ie.const_mul β))
    ((iw.const_mul (-Real.log Z - 1)).add (iq.const_mul Z)) he
  simp only [Pi.add_apply] at hm
  rw [integral_add ih (ie.const_mul _), integral_add (iw.const_mul _) (iq.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hn] at hm
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ hz]
  change _ ≤ (-Real.log Z - 1) * Z + Z * 1 at hm
  linarith only [hm]

end

variable {g : GaugeGroup} {l : Rect.Size} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ)

private theorem shift_energy (b : Rect.Site l) (U : Rect.Configuration g l) :
    Rect.wilsonEnergy (Mirror.shift b U) = Rect.wilsonEnergy U := by
  unfold Rect.wilsonEnergy
  refine Fintype.sum_equiv ((Equiv.addRight b).prodCongr (Equiv.refl Directions)) _ _ ?_
  rintro ⟨x,a⟩
  exact Rect.face_translate U x b a

theorem packed_trial {F : Rect.Configuration g l → ℝ} (hf : Continuous F)
    (hp : ∀ U, 0 < F U) {n : ℕ} (b : Fin n → Rect.Site l)
    (hn : (∫ U, ∏ j, F (Mirror.shift (b j) U) ∂(Rect.prior g l μ)) = 1) :
    n * Orbit.expect μ β (fun U => Real.log (F U)) +
      β * Orbit.expect μ β (fun U : Rect.Configuration g l => Rect.wilsonEnergy U) ≤
        -Real.log (Rect.normalizer μ l β) := by
  let W (U : Rect.Configuration g l) := Real.exp (-β * Rect.wilsonEnergy U)
  let L (U : Rect.Configuration g l) := W U * Real.log (F U)
  let ν := Rect.prior g l μ
  have hc : Continuous L :=
    ((continuous_const.mul (Rect.continuous_energy g l)).rexp).mul (hf.log fun x => (hp x).ne')
  have mp (j : Fin n) : MeasurePreserving (Mirror.shift (b j)) ν ν := Mirror.translate_mp μ _
  have hs (j : Fin n) : (∫ U, L (Mirror.shift (b j) U) ∂ν) = ∫ U, L U ∂ν := by
    have he := integral_map (μ := ν) (mp j).measurable.aemeasurable hc.aestronglyMeasurable
    rw [(mp j).map_eq] at he
    exact he.symm
  have hx : (∫ U, W U * Real.log (∏ j, F (Mirror.shift (b j) U)) ∂ν) =
      n * ∫ U, L U ∂ν := by
    have hi (U : Rect.Configuration g l) :
        W U * Real.log (∏ j, F (Mirror.shift (b j) U)) =
          ∑ j, L (Mirror.shift (b j) U) := by
      rw [Real.log_prod (fun _ _ => (hp _).ne'), Finset.mul_sum]
      simp only [W, L, shift_energy]
    simp_rw [hi]
    have ht (j : Fin n) : Integrable (fun U => L (Mirror.shift (b j) U)) ν :=
      (mp j).integrable_comp_of_integrable (compact_int hc)
    rw [integral_finsetSum _ (fun j _ => ht j)]
    simp [hs]
  have hq : Continuous (fun U => ∏ j, F (Mirror.shift (b j) U)) :=
    continuous_finsetProd _ fun j _ => hf.comp (continuous_pi fun e =>
      continuous_apply (e.1+b j,e.2))
  have ht := trial (Rect.continuous_energy g l) hq
    (fun _ => Finset.prod_pos fun _ _ => hp _) hn β
  dsimp only at ht
  rw [hx, mul_div_assoc] at ht
  exact ht

end Balance
