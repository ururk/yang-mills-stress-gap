import CountPressure
import CountSwap

/-! Reflection of a two-point measurement after exchanging two axes.
On the plane of the exchange the two mirrors differ by point inversion.
Translation invariance absorbs that inversion for identical marks. -/
noncomputable section
namespace Count
open WilsonCut YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

variable {g : GaugeGroup} {l : ℕ+} {C : WilsonFamily g} {B : Maxwell.Reference g}

private theorem reflect_integral (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hl : Even l.val) (β : ℝ) (F : Configuration g l → ℂ) (hf : Continuous F) :
    (∫ U, F U ∂wilsonLaw g l β μ) = ∫ U, F (timeMirrorLinks U) ∂wilsonLaw g l β μ := by
  obtain ⟨H,_,_,hs⟩ := split_energy g hl
  have hm : MeasurePreserving timeMirrorLinks (prior g l μ) (prior g l μ) := mirror_mp μ
  have hE (U : Configuration g l) : wilsonEnergy (timeMirrorLinks U) = wilsonEnergy U := by
    rw [hs,mirrorLinks_involutive g l,hs U,add_comm]
  have hc : Continuous (fun U : Configuration g l =>
      (Real.exp (-β * wilsonEnergy U) : ℂ) * F U) :=
    (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_energy g l)).rexp).mul hf
  have he := integral_map (μ := prior g l μ) hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at he
  simp only [hE] at he
  rw [wilson_integral,wilson_integral]
  exact congrArg (fun z : ℂ => z / _) he

private def realPair (C : WilsonFamily g) (v : C.Token) (N p : ℕ)
    (x : Site (C.period p * C.denominator N)) : ℝ :=
  (C.finiteMoment N p (fun _ : Fin 2 => v) (fun i => if i = 0 then 0 else x)).re

private theorem mirror_row (L : WilsonData B C) {v w : C.Token} {N p : ℕ}
    (hl : Even (C.period p * C.denominator N).val)
    (hv : ∀ x U, C.insertion N p w (timeMirror x) U =
      star (C.insertion N p v x (timeMirrorLinks U)))
    (x : Site (C.period p * C.denominator N)) :
    realPair C w N p (timeMirror x) = realPair C v N p x := by
  let _ := C.probability
  let _ := C.invariantHaar
  have hz : timeMirror (0 : Site (C.period p * C.denominator N)) = 0 := by
    funext i
    change (if i = timeAxis then -(0 : ZMod (C.period p * C.denominator N).val) else 0) = 0
    rw [neg_zero,ite_self]
  have h0 := hv 0
  rw [hz] at h0
  unfold realPair WilsonFamily.finiteMoment
  simp only [Fin.prod_univ_two,if_true,if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  rw [reflect_integral C.haar hl (C.beta N p) (fun U => C.insertion N p v 0 U * C.insertion N p v x U)
    ((L.regular.continuous N p v 0).mul (L.regular.continuous N p v x))]
  simp only [h0,hv,← star_mul']
  simp only [Complex.star_def,integral_conj,Complex.conj_re]

private theorem neg_row (L : WilsonData B C) (v : C.Token) (N p : ℕ)
    (x : Site (C.period p * C.denominator N)) : realPair C v N p (-x) = realPair C v N p x := by
  let _ := C.probability
  unfold realPair
  apply congrArg Complex.re
  unfold WilsonFamily.finiteMoment
  simp only [Fin.prod_univ_two,if_true,if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  refine (integral_translate C.haar (C.beta N p) x
    (fun U => C.insertion N p v 0 U * C.insertion N p v (-x) U)
    ((L.regular.continuous N p v 0).mul (L.regular.continuous N p v (-x)))).trans ?_
  apply integral_congr_ae
  filter_upwards with U
  rw [← L.translate N p v 0 x U,← L.translate N p v (-x) x U,zero_add,neg_add_cancel,mul_comm]

private theorem plane_swap (a b : ZMod l.val) :
    timeMirror (Pi.single (0:Axis) b + Pi.single timeAxis a : Site l) =
    swapSite (-(timeMirror (Pi.single (0:Axis) a + Pi.single timeAxis b))) := by
  have hn : (0:Axis) ≠ timeAxis := by decide
  funext i
  by_cases hi : i = 0
  · subst i
    simp [timeMirror,swapSite,swapAxis,hn,hn.symm]
  by_cases ht : i = timeAxis
  · subst i
    simp [timeMirror,swapSite,swapAxis,hn,hn.symm]
  simp [timeMirror,swapSite,swapAxis,hi,ht,Equiv.swap_apply_of_ne_of_ne hi ht]

theorem even_swap (L : WilsonData B C) {v w : C.Token}
    (hv : WilsonPair.Reflected C v) (hs : Symmetry C v w) :
    ∀ᶠ N in atTop, ∀ p H (hH : (C.period p).val = 2*H) (n j : ℕ),
      alongPair C (L.starToken w) N p H hH (j:ZMod H) n =
        alongPair C v N p H hH (n:ZMod H) j := by
  filter_upwards [hv,L.reflection w,swapped_pair L hs] with N hvN hwN hswap p H hH n j
  have hl : Even (C.period p * C.denominator N).val := by
    rw [PNat.mul_coe,hH]
    exact (even_two.mul_right _).mul_right _
  let x := atSite C N p H hH (n:ZMod H) + tick C N p (2*j)
  let y := atSite C N p H hH (j:ZMod H) + tick C N p (2*n)
  have hy : timeMirror y = swapSite (-(timeMirror x)) := by
    dsimp only [x,y]
    rw [atSite_nat,atSite_nat]
    exact plane_swap _ _
  change realPair C (L.starToken w) N p y = realPair C v N p x
  calc
    _ = realPair C w N p (timeMirror y) := by
      have h := mirror_row L hl (hwN p) (timeMirror y)
      rwa [time_involutive] at h
    _ = realPair C v N p (-(timeMirror x)) := by
      rw [hy]
      exact congrArg Complex.re (hswap p _).symm
    _ = realPair C v N p (timeMirror x) := neg_row L v N p _
    _ = realPair C v N p x := mirror_row L hl (hvN p) x

end Count
