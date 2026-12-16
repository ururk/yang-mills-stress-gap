import CountPressure

/-! Split an arbitrary token into two time-reflected tokens. Pairing it
with itself and pairing its reflection with itself cancel the mixed terms. -/
noncomputable section
namespace Count
open WilsonPair WilsonCut YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

def Parts (L : WilsonData B C) (w r s : C.Token) : Prop :=
  ∀ N p x U,
    C.insertion N p r x U = (2:ℂ)⁻¹ *
      (C.insertion N p w x U + C.insertion N p (L.starToken w) x U) ∧
    C.insertion N p s x U = (2:ℂ)⁻¹ *
      (-Complex.I * C.insertion N p w x U + Complex.I * C.insertion N p (L.starToken w) x U)

theorem split_token (L : WilsonData B C) (w : C.Token) :
    ∃ r s : C.Token, Reflected C r ∧ Reflected C s ∧ Parts L w r s := by
  obtain ⟨⟨d,u⟩,rfl⟩ := L.raw.onto w
  refine ⟨_,_,symmetrize L d u,symmetrize L d (-Complex.I • u),?_⟩
  intro N p x U
  have lin := L.raw.linear N p d x U
  rw [← L.raw.tokenOS]
  have hj : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
  constructor
  · exact (lin.map_smul _ _).trans (by rw [lin.map_add]; rfl)
  · rw [map_smulₛₗ,hj]
    exact (lin.map_smul _ _).trans (by rw [lin.map_add,lin.map_smul,lin.map_smul];rfl)

private theorem split_scalar (a b c d : ℂ) :
    a*b + c*d = 2*((2⁻¹*(a+c))*(2⁻¹*(b+d)) -
      (2⁻¹*(-Complex.I*a+Complex.I*c))*(2⁻¹*(-Complex.I*b+Complex.I*d))) := by
  linear_combination ((a-c)*(b-d)/2) * Complex.I_sq

theorem Parts.pair {L : WilsonData B C} {w r s : C.Token} (h : Parts L w r s)
    (N p : ℕ) (x : Fin 2 → Site (C.period p * C.denominator N)) :
    let F := fun v => (C.finiteMoment N p (fun _ : Fin 2 => v) x).re
    F w + F (L.starToken w) = 2*(F r - F s) := by
  let _ := C.probability
  let _ := wilson_probability g (C.period p * C.denominator N) (C.beta N p) C.haar
  let μ := wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar
  let f := fun v U => ∏ i : Fin 2, C.insertion N p v (x i) U
  have hi (v : C.Token) : Integrable (f v) μ :=
    (show Continuous (f v) from continuous_finsetProd _ fun _ _ =>
      L.regular.continuous _ _ _ _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have he : (∫ U, f w U ∂μ) + (∫ U, f (L.starToken w) U ∂μ) =
      (2:ℂ) * ((∫ U, f r U ∂μ) - ∫ U, f s U ∂μ) := by
    rw [← integral_add (hi _) (hi _),← integral_sub (hi _) (hi _),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    simp only [f,Fin.prod_univ_two,(h N p _ U).1,(h N p _ U).2]
    exact split_scalar _ _ _ _
  simpa only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,sub_zero] using! congrArg Complex.re he

theorem Parts.along {L : WilsonData B C} {w r s : C.Token} (h : Parts L w r s)
    (N p H : ℕ) (hH : (C.period p).val = 2*H) (x : ZMod H) (n : ℕ) :
    alongPair C w N p H hH x n + alongPair C (L.starToken w) N p H hH x n =
      2 * (alongPair C r N p H hH x n - alongPair C s N p H hH x n) :=
  h.pair N p (fun i => if i = 0 then 0 else atSite C N p H hH x + tick C N p (2*n))

end Count
