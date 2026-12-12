import CutCompact
import CutHaar
import CutLocal
import Reflection

/-!
A reflected pair on the finite periodic Wilson lattice equals an ordinary
pair at the sum of the two time offsets. The proof translates the integration
variable in the original Wilson expectation.
-/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson MeasureTheory

variable {g : GaugeGroup} {l : ℕ+} {C : WilsonFamily g} {B : Maxwell.Reference g}

theorem translate_energy (b : Site l) (U : Configuration g l) :
    wilsonEnergy (g := g) (l := l) (fun e => U (e.1 + b, e.2)) = wilsonEnergy U := by
  unfold wilsonEnergy
  refine Fintype.sum_equiv ((Equiv.addRight b).prodCongr (Equiv.refl Directions)) _ _ ?_
  rintro ⟨x, d⟩
  simp [plaquette, add_right_comm x (Pi.single _ _) b]

theorem integral_translate (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) (b : Site l) (F : Configuration g l → ℂ) (hF : Continuous F) :
    (∫ U, F U ∂wilsonLaw g l β μ) =
      ∫ U, F (fun e => U (e.1 + b, e.2)) ∂wilsonLaw g l β μ := by
  have hm := translate_mp μ b
  have hc : Continuous (fun U : Configuration g l =>
      (Real.exp (-β * wilsonEnergy U) : ℂ) * F U) :=
    (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_energy g l)).rexp).mul hF
  have he := integral_map (μ := prior g l μ) hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at he
  simp only [translate_energy] at he
  rw [wilson_integral, wilson_integral]
  exact congrArg (fun z : ℂ => z / _) he

lemma mirror_tick_add (C : WilsonFamily g) (N p a : ℕ) :
    timeMirror (tick C N p a) + tick C N p a = 0 := by
  funext i
  rw [Pi.add_apply]
  by_cases h : i = timeAxis <;> simp [tick, timeMirror, h]
  · exact neg_add_cancel _
  · exact zero_add _

lemma tick_add (C : WilsonFamily g) (N p a b : ℕ) :
    tick C N p b + tick C N p a = tick C N p (a+b) := by
  funext i
  rw [Pi.add_apply]
  by_cases h : i = timeAxis <;> simp [tick, h, add_mul]
  · exact (add_comm _ _).trans (Nat.cast_add _ _).symm
  · exact zero_add _

theorem pair_cross (L : WilsonData B C) {v : C.Token} {N : ℕ}
    (hv : ∀ p x U, C.insertion N p v (timeMirror x) U =
      star (C.insertion N p v x (timeMirrorLinks U))) (p a b : ℕ) :
    (∫ U, star (C.insertion N p v (tick C N p a) (timeMirrorLinks U)) *
      C.insertion N p v (tick C N p b) U
      ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) =
    C.finiteMoment N p (fun _ : Fin 2 => v) (fun i => if i = 0 then 0 else tick C N p (a+b)) := by
  let _ := C.probability
  let F := fun U => C.insertion N p v (timeMirror (tick C N p a)) U *
    C.insertion N p v (tick C N p b) U
  have hc : Continuous F :=
    (L.regular.continuous _ _ _ _).mul (L.regular.continuous _ _ _ _)
  refine Eq.trans ?_ ((integral_translate C.haar (C.beta N p) (tick C N p a) F hc).trans ?_)
  · apply integral_congr_ae
    filter_upwards with U
    unfold F
    rw [hv]
  · unfold WilsonFamily.finiteMoment
    apply integral_congr_ae
    filter_upwards with U
    unfold F
    rw [← L.translate N p v (timeMirror (tick C N p a)) (tick C N p a) U,
      ← L.translate N p v (tick C N p b) (tick C N p a) U, mirror_tick_add, tick_add]
    simp [Fin.prod_univ_two]

theorem tick_raw (C : WilsonFamily g) (v : C.Token) (N p j : ℕ) :
    C.finiteMoment N p (fun _ : Fin 2 => v) (fun i => if i = 0 then 0 else tick C N p (j+1)) =
      WilsonPair.raw C v j p N := by
  unfold WilsonPair.raw
  congr 1
  funext i a
  fin_cases i
  · simp [WilsonPair.sites, WilsonPair.coordinate]
    exact Nat.cast_zero.symm
  · by_cases h : a = timeAxis <;> simp [WilsonPair.sites, WilsonPair.coordinate, tick, h]
    exact Nat.cast_zero.symm

end WilsonCut
