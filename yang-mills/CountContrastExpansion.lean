import CountContrast

/-! Linear dependence of the strip on its mark and expansion of
four subtracted insertions into sixteen ordinary separated readings. -/
noncomputable section
namespace Count
open Thermal WilsonStrip WilsonCut YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

theorem strip_product (w F : Triple X) (x y : X) :
    strip μ w F (x,y) =
      ∫ z : X × X × X, (star (w (z.1,x,z.2.1)) * w (z.1,y,z.2.2)) * F z
        ∂μ.prod (μ.prod μ) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let f := fun z : X × X × X => star (w (z.1,x,z.2.1)) * w (z.1,y,z.2.2) * F z
  have hf : Continuous f := by unfold f; fun_prop
  rw [integral_prod f (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rw [strip_apply]
  symm
  apply integral_congr_ae
  filter_upwards with t
  exact integral_prod (μ := μ) (ν := μ) (fun p => f (t,p))
    ((hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem strip_sub (w F G : Triple X) :
    strip μ w F - strip μ w G = strip μ w (F-G) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  ext ⟨x,y⟩ : 1
  have hi (L : Triple X) :
      Integrable (fun z : X × X × X => star (w (z.1,x,z.2.1)) * w (z.1,y,z.2.2) * L z)
        (μ.prod (μ.prod μ)) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  simp only [ContinuousMap.sub_apply,strip_product,mul_sub]
  exact (integral_sub (hi F) (hi G)).symm

end

def sign4 (σ : Fin 4 → Bool) : ℝ := ∏ i, if σ i then -1 else 1

theorem signed_expand (a b : Fin 4 → ℂ) :
    (∏ i, (a i - b i)) =
      ∑ σ : Fin 4 → Bool, (sign4 σ : ℂ) * ∏ i, (if σ i then b i else a i) := by
  let f (i : Fin 4) (c : Bool) :=
    (((if c then -1 else 1 : ℝ) : ℂ)) * (if c then b i else a i)
  have hf (i : Fin 4) : ∑ c, f i c = a i - b i := by
    simp [f]
    ring
  simp_rw [← hf]
  rw [Fintype.prod_sum (κ := fun _ : Fin 4 => Bool) f]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [sign4,Complex.ofReal_prod,← Finset.prod_mul_distrib]

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

def moment4 (C : WilsonFamily g) (v : C.Token) (N p : ℕ)
    (u : Fin 4 → Site (C.period p * C.denominator N)) :=
  (C.finiteMoment N p (fun _ : Fin 4 => v)
    (fun i => u i + tick C N p (2*i.val))).re

def fourthDiff (C : WilsonFamily g) (v : C.Token) (N p : ℕ)
    (b c : Site (C.period p * C.denominator N)) :=
  ∑ σ : Fin 4 → Bool, sign4 σ * moment4 C v N p (fun i => if σ i then c else b)

def productDiff (C : WilsonFamily g) (v : C.Token) (N p : ℕ)
    (b c : Site (C.period p * C.denominator N))
    (U : Configuration g (C.period p * C.denominator N)) :=
  ∏ i : Fin 4, (C.insertion N p v (b + tick C N p (2*i.val)) U -
    C.insertion N p v (c + tick C N p (2*i.val)) U)

theorem productDiff_cont (hr : WilsonRegularity C) (v : C.Token) (N p : ℕ)
    (b c : Site (C.period p * C.denominator N)) :
    Continuous (productDiff C v N p b c) :=
  continuous_finsetProd _ fun _ _ =>
    (hr.continuous _ _ _ _).sub (hr.continuous _ _ _ _)

theorem productDiff_integral (hr : WilsonRegularity C) (v : C.Token) (N p : ℕ)
    (b c : Site (C.period p * C.denominator N)) :
    (∫ U, productDiff C v N p b c U
      ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar).re =
      fourthDiff C v N p b c := by
  let _ := C.probability
  let _ := wilson_probability g (C.period p * C.denominator N) (C.beta N p) C.haar
  let f (σ : Fin 4 → Bool) (U : Configuration g (C.period p * C.denominator N)) :=
    ∏ i : Fin 4, C.insertion N p v ((if σ i then c else b) + tick C N p (2*i.val)) U
  have hf (σ : Fin 4 → Bool) : Continuous (f σ) :=
    continuous_finsetProd _ fun _ _ => hr.continuous _ _ _ _
  have he : productDiff C v N p b c =
      fun U => ∑ σ, (sign4 σ : ℂ) * f σ U := by
    funext U
    refine (signed_expand
      (fun i => C.insertion N p v (b + tick C N p (2*i.val)) U)
      (fun i => C.insertion N p v (c + tick C N p (2*i.val)) U)).trans ?_
    refine Finset.sum_congr rfl fun σ _ => congrArg ((sign4 σ : ℂ) * ·)
      (Finset.prod_congr rfl fun i _ => ?_)
    split <;> rfl
  simp only [he]
  rw [integral_finsetSum, Complex.re_sum]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, Complex.re_ofReal_mul]
    rfl
  intro σ _
  exact (continuous_const.mul (hf σ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Count
