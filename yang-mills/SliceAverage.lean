import SliceCross
import SliceAverageScalar

/-! An averaged square of four log densities. Integrating the two
products separately avoids a supremum over assignments of the pins. -/
noncomputable section
namespace Slice
open MeasureTheory Real

variable {I X : Type} [Fintype I] [MeasurableSpace X] (μ : Measure X)

def weight (f : Pair I X → ℝ) (z u : Pair I X) :=
  let L := f z * f u
  let R := f (z.1,u.2) * f (u.1,z.2)
  (L+R)*(log (L/R))^2

def average (p : Pair I X → ℝ) (s t a b : Finset I) (z : Pair I X) :=
  (∫ w, weight (pin μ p a b) z (mix s t z w) ∂law I μ) / pin μ p s t z

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [BorelSpace X] [IsProbabilityMeasure μ] {p : Pair I X → ℝ}

omit [Fintype I] [MeasurableSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] in
theorem weight_cont {f : Pair I X → ℝ} (hc : Continuous f) (hp : ∀ z, 0 < f z) :
    Continuous (Function.uncurry (weight f)) := by
  let L (v : Pair I X × Pair I X) := f v.1 * f v.2
  let R (v : Pair I X × Pair I X) := f (v.1.1,v.2.2) * f (v.2.1,v.1.2)
  have hl : Continuous L := (hc.comp continuous_fst).mul (hc.comp continuous_snd)
  have hr : Continuous R :=
    (hc.comp (continuous_fst.fst.prodMk continuous_snd.snd)).mul
      (hc.comp (continuous_snd.fst.prodMk continuous_fst.snd))
  have hn (v) : 0 < R v := mul_pos (hp _) (hp _)
  exact (hl.add hr).mul (((hl.div hr fun v => (hn v).ne').log
    fun v => (div_pos (mul_pos (hp _) (hp _)) (hn v)).ne').pow 2)

theorem average_cont (hc : Continuous p) (hp : ∀ z, 0 < p z) (s t a b : Finset I) :
    Continuous (average μ p s t a b) := by
  have hf := weight_cont (pin_cont μ hc a b) (pin_pos μ hc hp a b)
  have he := continuous_parametric_integral_of_continuous (μ := law I μ)
    (f := fun z w => weight (pin μ p a b) z (mix s t z w))
    (hf.comp (continuous_fst.prodMk (mix_cont s t))) isCompact_univ
  rw [Measure.restrict_univ] at he
  exact he.div (pin_cont μ hc s t) (fun z => (pin_pos μ hc hp s t z).ne')

theorem average_bound [DecidableEq I] (hc : Continuous p) (hp : ∀ z, 0 < p z)
    {s t a b : Finset I} (hs : s ⊆ a) (ht : t ⊆ b) (z : Pair I X) :
    let f := pin μ p a b z
    let r := odds μ p s t a b z
    f * log r - f + f / r ≤ average μ p s t a b z := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let f := pin μ p a b
  let L (w : Pair I X) := f z * f (mix s t z w)
  let R (w : Pair I X) := f (z.1,(mix s t z w).2) * f ((mix s t z w).1,z.2)
  have hf : Continuous f := pin_cont μ hc a b
  have hf' : ∀ u, 0 < f u := pin_pos μ hc hp a b
  have hm : Continuous (fun w => mix s t z w) :=
    (mix_cont s t).comp (continuous_const.prodMk continuous_id)
  have hl : Integrable L (law I μ) :=
    (continuous_const.mul (hf.comp hm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hr : Integrable R (law I μ) :=
    ((hf.comp (continuous_const.prodMk hm.snd)).mul
      (hf.comp (hm.fst.prodMk continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (∫ w, L w ∂law I μ) = pin μ p a b z * pin μ p s t z := by
    unfold L
    rw [integral_const_mul]
    change f z * pin μ (pin μ p a b) s t z = _
    rw [pin_pin μ hc, Finset.inter_eq_right.mpr hs, Finset.inter_eq_right.mpr ht]
  have hg : (∫ w, R w ∂law I μ) = pin μ p a t z * pin μ p s b z := by
    refine (product_cross μ f s t z).trans ?_
    unfold f
    rw [pin_pin μ hc, pin_pin μ hc, Finset.inter_univ, Finset.inter_univ,
      Finset.inter_eq_right.mpr hs, Finset.inter_eq_right.mpr ht]
  let r := odds μ p s t a b z
  have h0 := pin_pos μ hc hp s t z
  have h1 := mul_pos (pin_pos μ hc hp a t z) (pin_pos μ hc hp s b z)
  have h2 : 0 < r := odds_pos μ hc hp s t a b z
  have hid : (∫ w, L w ∂law I μ) = r * (∫ w, R w ∂law I μ) := by
    rw [he,hg]
    exact (div_mul_cancel₀ _ h1.ne').symm
  have hi : Integrable (fun w => weight f z (mix s t z w)) (law I μ) :=
    compact_int ((weight_cont hf hf').comp (continuous_const.prodMk hm))
  have bound := average_compare (law I μ) (L:=L) (R:=R) (fun _ => mul_pos (hf' _) (hf' _))
    (fun _ => mul_pos (hf' _) (hf' _)) h2 hl hr hi hid
  rw [show (∫ w, R w ∂law I μ) = (∫ w, L w ∂law I μ) / r from
    (eq_div_iff h2.ne').mpr ((mul_comm _ _).trans hid.symm),he] at bound
  change f z * log r - f z + f z / r ≤ _ / pin μ p s t z
  rw [le_div_iff₀ h0]
  apply le_trans _ bound
  change _ ≤ f z * _ * _ - f z * _ + f z * _ / r
  exact le_of_eq (by ring)

end Slice
