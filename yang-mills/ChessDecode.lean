import BondProjection

/-! A continuous test charging at least one unit across each admissible
exchange bounds the odd projection from below. Each bulk assignment can
be compared with every assignment on the opposite boundary. -/
noncomputable section
namespace Chess
open Bond Slice MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut Classical

private theorem two_sums {I : Type} [Fintype I] [Nonempty I] (v w p q : I → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : ∀ i j, 1 ≤ p i + q j) :
    (∑ i, ((v i - 2 * (v i * p i)) + (w i - 2 * (w i * q i)))) ≤ |∑ i, (v i - w i)| := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  have lower (m : ℝ) (hm : 0 ≤ m) (ha : m ≤ ∑ i, v i) (hb : m ≤ ∑ i, w i) :
      m ≤ (∑ i, v i * p i) + ∑ i, w i * q i := by
    calc
      m = m * 1 := (mul_one _).symm
      _ ≤ m * (p j + q k) := mul_le_mul_of_nonneg_left (h j k) hm
      _ ≤ (∑ i, v i) * p j + (∑ i, w i) * q k := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (hp j))
          (mul_le_mul_of_nonneg_right hb (hq k))
      _ ≤ _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact add_le_add
          (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hj i hi) (hv i))
          (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hk i hi) (hw i))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rcases le_total (∑ i, v i) (∑ i, w i) with hle|hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith only [lower _ (Finset.sum_nonneg fun i _ => hv i) le_rfl hle]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith only [lower _ (Finset.sum_nonneg fun i _ => hw i) hle le_rfl]

section
variable {E X : Type} (A B : E → Prop)

private theorem opposite (hab : ∀ e, B e → ¬ A e) (s t : Mask E) (z : Pair E X) :
    ∃ P : E → Prop, ((∀ e, A e → P e) ∧ (∀ e, B e → ¬ P e)) ∧
      flipAt P (flipAt (bulk A B s) z) = flipAt (full A B t) z := by
  let P (e : E) := ¬ (bulk A B s e ↔ full A B t e)
  refine ⟨P,⟨?_,?_⟩,?_⟩
  · intro e he
    simp [P,bulk,full,he]
  · intro e he
    simp [P,bulk,full,he,hab e he]
  apply Prod.ext <;> funext e <;> by_cases hs : bulk A B s e <;> by_cases ht : full A B t e <;>
    simp [P,flipAt,WilsonCut.splice,hs,ht]

variable [Fintype E] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace.MetrizableSpace X]

private theorem decode_aux (μ : Measure X) [IsProbabilityMeasure μ] (hab : ∀ e, B e → ¬ A e)
    {d F : Pair E X → ℝ} (hd : Continuous d) (hd' : ∀ z, 0 ≤ d z)
    (hc : Continuous F) (hn : ∀ z, 0 ≤ F z)
    (hf : ∀ P : E → Prop, ((∀ e, A e → P e) ∧ (∀ e, B e → ¬ P e)) →
      ∀ z, 1 ≤ F z + F (flipAt P z)) :
    (∫ z, d z ∂law E μ) - 2 * (∫ z, d z * F z ∂law E μ) ≤
      ∫ z, |project A B d z| ∂law E μ := by
  let ν := law E μ
  let D (z : Pair E X) := d z - 2 * (d z * F z)
  have hD : Continuous D := hd.sub (continuous_const.mul (hd.mul hc))
  let M := 2 * (Fintype.card (Mask E) : ℝ)
  have hp : 0 < M := by unfold M; positivity
  have he (P : E → Prop) : (∫ z, D (flipAt P z) ∂ν) = ∫ z, D z ∂ν := by
    have hm : MeasurePreserving (flipAt P) ν ν := flip_mp μ P
    have hx := integral_map (μ:=ν) hm.measurable.aemeasurable hD.aestronglyMeasurable
    rw [hm.map_eq] at hx
    exact hx.symm
  have hi (P : E → Prop) : Integrable (fun z => D (flipAt P z)) ν :=
    compact_int (hD.comp (flip_cont P))
  let pair (s : Mask E) (z : Pair E X) := D (flipAt (bulk A B s) z) + D (flipAt (full A B s) z)
  have ht (s) (_ : s ∈ Finset.univ) : Integrable (pair s) ν :=
    (hi (bulk A B s)).add (hi (full A B s))
  have ha (s) : (∫ z, pair s z ∂ν) = (∫ z, D z ∂ν) + ∫ z, D z ∂ν := by
    unfold pair
    rw [integral_add (hi _) (hi _), he, he]
  have hj : Continuous (project A B d) := by
    unfold project
    exact (continuous_finsetSum _ fun s _ => (hd.comp (flip_cont (bulk A B s))).sub
      (hd.comp (flip_cont (full A B s)))).div_const _
  calc
    _ = ∫ z, D z ∂ν := by
      have hi' : Integrable (fun z => d z * F z) ν := compact_int (hd.mul hc)
      unfold D
      rw [integral_sub (compact_int hd) (hi'.const_mul 2), integral_const_mul]
    _ = ∫ z, (∑ s, pair s z) / M ∂ν := by
      rw [integral_div, integral_finsetSum _ ht]
      simp_rw [ha]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, eq_div_iff hp.ne']
      unfold M
      ring
    _ ≤ _ := by
      refine integral_mono ((integrable_finsetSum _ ht).div_const M) (compact_int hj.abs) ?_
      intro z
      change (∑ s, pair s z) / M ≤ |project A B d z|
      rw [project, abs_div, abs_of_pos hp]
      apply div_le_div_of_nonneg_right _ hp.le
      refine two_sums (fun s => d (flipAt (bulk A B s) z)) (fun t => d (flipAt (full A B t) z))
        (fun s => F (flipAt (bulk A B s) z)) (fun t => F (flipAt (full A B t) z))
        (fun _ => hd' _) (fun _ => hd' _) (fun _ => hn _) (fun _ => hn _) ?_
      intro s t
      obtain ⟨P,hP,hz⟩ := opposite A B hab s t z
      rw [← hz]
      exact hf P hP _

end

theorem decode {g : GaugeGroup} {l : Rect.Size} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) (h : ℕ+) {F : Twins g l → ℝ} (hc : Continuous F) (hn : ∀ z, 0 ≤ F z)
    (hf : ∀ P : Rect.Edge l → Prop, Cut h P → ∀ z, 1 ≤ F z + F (flipAt P z)) :
    (Rect.normalizer μ l β)^2 - 2 * (∫ z, density β z * F z ∂prior₂ g l μ) ≤
      ∫ z, |project (level (3*h.val)) (level h.val) (density β) z| ∂prior₂ g l μ := by
  rw [← density_integral μ β l]
  refine decode_aux (level (3*h.val)) (level h.val) μ ?_ (density_cont g l β) ?_ hc hn hf
  · intro e he he'
    have ht : h.val < 3*h.val := lt_mul_of_one_lt_left h.property (by decide)
    exact ht.ne (he.symm.trans he')
  · intro z
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

end Chess
