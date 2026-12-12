import SlicePressure

/-! Compare the Gram kernel of two slices with agreement of continuous
probability labels. Disagreement along either intervening edge contributes
through its conditional integral. -/
noncomputable section
namespace Cluster
open MeasureTheory Slice

structure Labels (X : Type) [TopologicalSpace X] (k : ℕ+) where
  val : Fin k.val → X → ℝ
  cont : ∀ i, Continuous (val i)
  nn : ∀ i x, 0 ≤ val i x
  norm : ∀ x, ∑ i, val i x = 1

variable {X : Type} [TopologicalSpace X] {k : ℕ+}

def agree (L : Labels X k) (x z : X) := ∑ i, L.val i x * L.val i z

theorem Labels.le_one (L : Labels X k) (i : Fin k.val) (x : X) : L.val i x ≤ 1 :=
  (Finset.single_le_sum (f:=fun j => L.val j x) (fun j _ => L.nn j x)
    (Finset.mem_univ i)).trans_eq (L.norm x)

theorem agree_nonneg (L : Labels X k) (x z : X) : 0 ≤ agree L x z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (L.nn i x) (L.nn i z)

theorem agree_le (L : Labels X k) (x z : X) : agree L x z ≤ 1 :=
  (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_of_le_one_right (L.nn i x) (L.le_one i z)).trans_eq (L.norm x)

theorem agree_cont (L : Labels X k) : Continuous (Function.uncurry (agree L)) :=
  continuous_finsetSum Finset.univ fun i _ =>
    ((L.cont i).comp continuous_fst).mul ((L.cont i).comp continuous_snd)

variable [MeasurableSpace X]

def leak (μ : Measure X) (v : X → X → ℝ) (L : Labels X k) (x : X) :=
  ∫ y, (v x y)^2 * (1 - agree L x y) ∂μ

theorem leak_nonneg (μ : Measure X) (v : X → X → ℝ) (L : Labels X k) (x : X) :
    0 ≤ leak μ v L x :=
  integral_nonneg fun y => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (agree_le L x y))

variable [CompactSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {v : X → X → ℝ}

theorem leak_cont (hv : State μ v) (L : Labels X k) : Continuous (leak μ v L) :=
  integral_cont μ (f:=fun x y => (v x y)^2 * (1 - agree L x y))
    ((hv.cont.pow 2).mul (continuous_const.sub (agree_cont L)))

omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X] in
private theorem sqrt_loss (L : Labels X k) (x z y : X) :
    Real.sqrt (1 - agree L x z) ≤
      Real.sqrt (1 - agree L x y) + Real.sqrt (1 - agree L z y) := by
  have ht (i : Fin k.val) :
      L.val i x * L.val i y + L.val i z * L.val i y ≤ L.val i x * L.val i z + L.val i y := by
    have h1 := mul_nonneg (L.nn i y) (mul_nonneg
      (sub_nonneg.mpr (L.le_one i x)) (sub_nonneg.mpr (L.le_one i z)))
    have h2 := mul_nonneg (sub_nonneg.mpr (L.le_one i y)) (mul_nonneg (L.nn i x) (L.nn i z))
    linarith only [h1, h2]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, L.norm] at hs
  change agree L x y + agree L z y ≤ agree L x z + 1 at hs
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (sub_nonneg.mpr (agree_le L x y)),
    Real.sq_sqrt (sub_nonneg.mpr (agree_le L z y))]
  linarith only [hs, mul_nonneg (Real.sqrt_nonneg (1 - agree L x y))
    (Real.sqrt_nonneg (1 - agree L z y))]

omit [TopologicalSpace.MetrizableSpace X] in
theorem gram_label (hv : State μ v) (L : Labels X k) (x z : X) :
    (gram μ v x z)^2 ≤ agree L x z * ((row μ v x)^2 * (row μ v z)^2) +
      2 * (leak μ v L x * (row μ v z)^2 + (row μ v x)^2 * leak μ v L z) := by
  let u (p y : X) := v p y * Real.sqrt (1 - agree L p y)
  have hu (p : X) : Continuous (u p) :=
    (section_cont hv p).mul (continuous_const.sub
      ((agree_cont L).comp (continuous_const.prodMk continuous_id))).sqrt
  have hu2 (p : X) : (∫ y, u p y ^ 2 ∂μ) = leak μ v L p := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change (u p y)^2 = (v p y)^2 * (1 - agree L p y)
    unfold u
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (agree_le L p y))]
  have h0 := integral_cs μ (section_cont hv x) (section_cont hv z)
  have h1 := integral_cs μ (hu x) (section_cont hv z)
  have h2 := integral_cs μ (section_cont hv x) (hu z)
  rw [← row_sq hv, ← row_sq hv] at h0
  rw [hu2, ← row_sq hv] at h1
  rw [hu2, ← row_sq hv] at h2
  let a := ∫ y, u x y * v z y ∂μ
  let b := ∫ y, v x y * u z y ∂μ
  let d := Real.sqrt (1 - agree L x z)
  have hd : d * gram μ v x z ≤ a + b := by
    have ha : Integrable (fun y => u x y * v z y) μ := compact_int ((hu x).mul (section_cont hv z))
    have hb : Integrable (fun y => v x y * u z y) μ := compact_int ((section_cont hv x).mul (hu z))
    unfold a b gram
    rw [← integral_const_mul, ← integral_add ha hb]
    refine integral_mono ((compact_int ((section_cont hv x).mul
      (section_cont hv z))).const_mul d) (ha.add hb) fun y => ?_
    change d * (v x y * v z y) ≤ u x y * v z y + v x y * u z y
    apply (mul_le_mul_of_nonneg_right (sqrt_loss L x z y)
      (mul_nonneg (hv.pos x y).le (hv.pos z y).le)).trans_eq
    unfold u
    ring
  have hg : 0 ≤ gram μ v x z := integral_nonneg fun y =>
    mul_nonneg (hv.pos x y).le (hv.pos z y).le
  have he := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hg) hd 2
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (agree_le L x z))] at he
  have hab : (a+b)^2 ≤ 2*(a^2+b^2) := by linarith only [sq_nonneg (a-b)]
  have hq : (a+b)^2 ≤ 2 * (leak μ v L x * (row μ v z)^2 +
      (row μ v x)^2 * leak μ v L z) :=
    hab.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num))
  have hq' : (gram μ v x z)^2 ≤ (row μ v x)^2 * (row μ v z)^2 := h0
  linarith only [he, hq, mul_le_mul_of_nonneg_left hq' (agree_nonneg L x z)]

end Cluster
