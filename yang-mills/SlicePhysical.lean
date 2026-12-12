import SliceBase
import SeamPositive

/-! Identify the two boundary variables of a pair of strips with
the spatial links in two opposite physical slices. -/

noncomputable section
namespace Slice
open Thermal MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut ComplexOrder

section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

private theorem weighted_loop (w : Triple X) {H : ℕ} [NeZero H]
    (A : (Fin H → X) → ℂ) (ha : Continuous A) :
    (∫ x : Fin H → X, (∏ i : Fin H, strip μ w 1 (x i,x (i+1))) * A x
      ∂Measure.pi (fun _ => μ)) =
    ∫ z : Arrays (Fin H) X, (∏ i : Fin H, localFactor w 1 (z.1 i) (z.1 (i+1))
      (z.2.1 i) (z.2.2.1 i) (z.2.2.2 i)) * A z.1 ∂arraysLaw (Fin H) μ := by
  rw [arrays_integral μ]
  · apply integral_congr_ae
    filter_upwards with x
    simp only [strip_apply, integral_mul_const]
    exact congrArg (· * A x) (independent μ (fun i => localFactor w 1 (x i) (x (i+1))))
  · unfold localFactor
    fun_prop

private theorem weighted_pair {K : Kernel X} (hs : Symmetric K)
    (hp : ∀ x y, 0 < K (x,y)) {A : X → X → ℝ} (ha : Continuous (Function.uncurry A)) :
    (∫ x : Fin 2 → X, (∏ i : Fin 2, K (x i,x (i+1))) * (A (x 0) (x 1) : ℂ)
      ∂Measure.pi (fun _ => μ)) =
    Complex.ofReal (∫ x, ∫ y, (K (x,y)).re^2 * A x y ∂μ ∂μ) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let B (z : X × X) := (K z).re^2 * A z.1 z.2
  have hB : Continuous B := ((Complex.continuous_re.comp K.continuous).pow 2).mul ha
  have hpair (x y : X) : K (x,y) * K (y,x) = (((K (x,y)).re^2 : ℝ) : ℂ) := by
    have hr : K (x,y) = ((K (x,y)).re : ℂ) :=
      Complex.eq_re_of_ofReal_le (r := 0) (by simpa using (hp x y).le)
    rw [← hs y x, hr, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re,
      Complex.ofReal_pow, sq]
  have hid (x : Fin 2 → X) :
      (∏ i : Fin 2, K (x i,x (i+1))) * (A (x 0) (x 1) : ℂ) =
      (B (MeasurableEquiv.finTwoArrow x) : ℂ) := by
    rw [Fin.prod_univ_two, zero_add, show (1:Fin 2) + 1 = 0 by decide,
      hpair, ← Complex.ofReal_mul]
    rfl
  simp_rw [hid]
  rw [integral_complex_ofReal, (measurePreserving_finTwoArrow μ).integral_comp' B,
    integral_prod B (hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
end

variable {g : GaugeGroup} {l : Rect.Size}

/-- Dependence only on the spatial links at time h. -/
def On (h : ℕ+) (F : Rect.Configuration g l → ℝ) : Prop :=
  ∀ U V, (∀ e, Rect.atSlice h.val e → U e = V e) → F U = F V

variable (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ) (h : ℕ+)

private lemma boltz_local {x x' : Rect.Configuration g l}
    (hx : ∀ e, Rect.atSlice h.val e → x e = x' e) (t a : Rect.Configuration g l) :
    Rect.boltz g l h.val β (t,x,a) = Rect.boltz g l h.val β (t,x',a) := by
  have hp : Rect.part h.val t x a = Rect.part h.val t x' a := by
    funext e
    unfold Rect.part
    split_ifs with h0 he
    · rfl
    · exact hx e he
    · rfl
  simp [Rect.boltz, hp]

theorem wave_local {x x' y y' : Rect.Configuration g l}
    (hx : ∀ e, Rect.atSlice h.val e → x e = x' e)
    (hy : ∀ e, Rect.atSlice h.val e → y e = y' e) :
    wave (Rect.prior g l μ) (Rect.axisKernel μ β h l) x y =
    wave (Rect.prior g l μ) (Rect.axisKernel μ β h l) x' y' := by
  simp only [wave, Rect.axisKernel, strip_apply, boltz_local β h hx, boltz_local β h hy]

private lemma read_spatial (hl : (l timeAxis).val = 2*2*h.val) (z : Rect.Samples g l 2)
    (i : Fin 2) (e : Rect.Edge l) (he : Rect.atSlice h.val e) :
    Rect.view h.val i (Rect.assemble h.val h.property hl z) e = z.1 (i+1) e := by
  rw [Rect.right_half h.val h.property hl (by decide) z i e (.inr he)]
  have h0 : ¬Rect.atSlice 0 e := fun hz => h.property.ne' (he.1.symm.trans hz.1)
  simp [Rect.part, h0, he]

variable [μ.IsHaarMeasure]

/-- The square of the normalized kernel integrates every continuous
joint test of the two opposite slices against the ordinary Wilson law.
The output of `view` at time h is read at 3h for strip 1 and h for strip 0. -/
theorem physical_joint (hl : (l timeAxis).val = 2*2*h.val)
    {A : Rect.Configuration g l → Rect.Configuration g l → ℝ}
    (hA : Continuous (Function.uncurry A))
    (hloc : ∀ x x' y y' : Rect.Configuration g l,
      (∀ e, Rect.atSlice h.val e → x e = x' e) →
      (∀ e, Rect.atSlice h.val e → y e = y' e) → A x y = A x' y') :
    (∫ x, ∫ y, (wave (Rect.prior g l μ) (Rect.axisKernel μ β h l) x y)^2 * A x y
      ∂(Rect.prior g l μ) ∂(Rect.prior g l μ)) =
    (∫ U, Real.exp (-β * Rect.wilsonEnergy U) *
      A (Rect.view h.val (1 : Fin 2) U) (Rect.view h.val (0 : Fin 2) U)
        ∂(Rect.prior g l μ)) / Rect.normalizer μ l β := by
  let ν := Rect.prior g l μ
  let w := Rect.boltz g l h.val β
  let K := Rect.axisKernel μ β h l
  have hz : partition ν K 2 = Rect.normalizer μ l β :=
    Rect.partition_eq μ h.val h.property hl (by decide) β
  have hz' : 0 < partition ν K 2 := hz.symm ▸ Rect.positive μ β l
  simp only [wave, div_pow, div_mul_eq_mul_div, integral_div]
  rw [Real.sq_sqrt hz'.le, hz]
  apply congrArg (· / Rect.normalizer μ l β)
  have hs : Symmetric K := strip_symm ν w 1 (by intros; simp)
  let L (x : Fin 2 → Rect.Configuration g l) : ℂ := (A (x 0) (x 1) : ℂ)
  have hc : Continuous L := Complex.continuous_ofReal.comp
    (hA.comp (f := fun x : Fin 2 → Rect.Configuration g l => (x 0, x 1))
      ((continuous_apply 0).prodMk (continuous_apply 1)))
  have hw := weighted_loop ν w L hc
  have hpair := weighted_pair ν hs (Seam.axis_strict μ β h l) hA
  have he := hpair.symm.trans hw
  unfold w at he
  simp_rw [Rect.product_density h.val h.property hl (by decide) β] at he
  let B (U : Rect.Configuration g l) := Real.exp (-β * Rect.wilsonEnergy U) *
    A (Rect.view h.val (1 : Fin 2) U) (Rect.view h.val (0 : Fin 2) U)
  have hv (i : Fin 2) : Continuous (Rect.view (g:=g) (l:=l) h.val i) :=
    continuous_pi fun _ => continuous_apply _
  have hB : Continuous B := (continuous_const.mul (Rect.continuous_energy g l)).rexp.mul
    (hA.comp ((hv 1).prodMk (hv 0)))
  have hm := Rect.assemble_mp μ h.val h.property hl
  have hi := integral_map (μ := arraysLaw (Fin 2) ν)
    hm.measurable.aemeasurable hB.aestronglyMeasurable
  rw [hm.map_eq] at hi
  apply Complex.ofReal_injective
  refine he.trans ?_
  rw [hi, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hr := hloc _ (z.1 0) _ (z.1 1) (read_spatial h hl z 1) (read_spatial h hl z 0)
  simp only [B, L, hr, Complex.ofReal_mul]

theorem physical (hl : (l timeAxis).val = 2*2*h.val)
    {F G : Rect.Configuration g l → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hf : On h F) (hg : On h G) :
    (∫ x, ∫ y, (wave (Rect.prior g l μ) (Rect.axisKernel μ β h l) x y)^2 * F x * G y
      ∂(Rect.prior g l μ) ∂(Rect.prior g l μ)) =
    (∫ U, Real.exp (-β * Rect.wilsonEnergy U) *
      F (Rect.view h.val (1 : Fin 2) U) * G (Rect.view h.val (0 : Fin 2) U)
        ∂(Rect.prior g l μ)) / Rect.normalizer μ l β := by
  simp only [mul_assoc]
  refine physical_joint μ β h hl (A := fun x y => F x * G y)
    ((hF.comp continuous_fst).mul (hG.comp continuous_snd)) ?_
  intro x x' y y' hx hy
  rw [hf x x' hx, hg y y' hy]

end Slice
