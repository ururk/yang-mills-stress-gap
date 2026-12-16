import FrostBase
import FrostOrder

/-! Integrate one plaquette through an edge that occurs exactly once
and is absent from the rest of the integrand. -/
noncomputable section
namespace Frost
open MeasureTheory
open YangMills (GaugeGroup Axis)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

private def changeLink (e : Rect.Edge l) (v : g.image)
    (U : Rect.Configuration g l) : Rect.Configuration g l :=
  fun f => if f = e then v * U f else U f

private theorem change_cont (e : Rect.Edge l) :
    Continuous (Function.uncurry (changeLink (g:=g) e)) := by
  apply continuous_pi
  intro f
  by_cases h : f = e
  · simp only [Function.uncurry,changeLink,if_pos h]
    exact continuous_fst.mul ((continuous_apply f).comp continuous_snd)
  simp only [Function.uncurry,changeLink,if_neg h]
  exact (continuous_apply f).comp continuous_snd

private theorem change_mp (μ : Measure g.image) [μ.IsHaarMeasure] (e : Rect.Edge l)
    (v : g.image) : MeasurePreserving (changeLink e v) (Rect.prior g l μ) (Rect.prior g l μ) := by
  let f (j : Rect.Edge l) (u : g.image) := if j = e then v*u else u
  have hf (j : Rect.Edge l) : MeasurePreserving (f j) μ μ := by
    by_cases hj : j = e
    · simp only [f,hj,if_true]
      exact measurePreserving_mul_left μ v
    simp only [f,hj,if_false]
    exact MeasurePreserving.id μ
  exact measurePreserving_pi (fun _ => μ) (fun _ => μ) hf

private theorem moved (U : Rect.Configuration g l) (x : Rect.Site l) (b a : Axis)
    (hne : b ≠ a) (hx : x + Pi.single a 1 ≠ x) (v : g.image) :
    Rect.plaquette (changeLink (x,b) v U) x b a = v * Rect.plaquette U x b a := by
  simp [Rect.plaquette,changeLink,hne.symm,hx,mul_assoc]

theorem leaf (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) (x : Rect.Site l) (b a : Axis) (hne : b ≠ a) (hx : x + Pi.single a 1 ≠ x)
    {F : Rect.Configuration g l → ℝ} (hc : Continuous F)
    (hi : ∀ U V, (∀ e, e ≠ (x,b) → U e = V e) → F U = F V) :
    (∫ U, Real.exp (-β * Mirror.w (Rect.plaquette U x b a)) * F U ∂(Rect.prior g l μ)) =
      z μ β * ∫ U, F U ∂(Rect.prior g l μ) := by
  let ν := Rect.prior g l μ
  let R := changeLink (g:=g) (x,b)
  let G (U : Rect.Configuration g l) := Real.exp (-β * Mirror.w (Rect.plaquette U x b a)) * F U
  have hp : Continuous (fun U : Rect.Configuration g l => Rect.plaquette U x b a) := by
    unfold Rect.plaquette
    fun_prop
  have hg : Continuous G := ((weight_cont g β).comp hp).mul hc
  have hi' (v : g.image) (U : Rect.Configuration g l) : F (R v U) = F U :=
    hi _ _ fun e he => if_neg he
  have ht (v : g.image) : (∫ U, G (R v U) ∂ν) = ∫ U, G U ∂ν := by
    have hm := change_mp μ (x,b) v
    have he := integral_map (μ:=ν) hm.measurable.aemeasurable hg.aestronglyMeasurable
    rw [hm.map_eq] at he
    exact he.symm
  have hs (U : Rect.Configuration g l) : (∫ v, G (R v U) ∂μ) = z μ β * F U := by
    have hmov (v : g.image) : Mirror.w (Rect.plaquette (R v U) x b a) =
        Mirror.w (Rect.plaquette U x b a * v) := by
      rw [show R = changeLink (g:=g) (x,b) from rfl,moved U x b a hne hx,Mirror.w_swap]
    simp only [G,hi',hmov]
    rw [integral_mul_const]
    exact congrArg (· * F U) (integral_mul_left_eq_self
      (fun v => Real.exp (-β * Mirror.w v)) (Rect.plaquette U x b a))
  have hint : Integrable (fun p : g.image × Rect.Configuration g l => G (R p.1 p.2))
      (μ.prod ν) := Slice.compact_int (hg.comp (change_cont _))
  calc
    _ = ∫ v, ∫ U, G (R v U) ∂ν ∂μ := by
      simp only [ht,integral_const,probReal_univ,one_smul]
      rfl
    _ = ∫ U, ∫ v, G (R v U) ∂μ ∂ν := integral_integral_swap (f:=fun v U => G (R v U)) hint
    _ = _ := by simp only [hs]; rw [integral_const_mul]

end Frost
