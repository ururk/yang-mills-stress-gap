import OrbitGlobal
import OrbitHard

/-! Gauge fixing preserves the entire law of a measurable invariant.
In particular it applies at every energy threshold, including atoms. -/
noncomputable section
namespace Orbit
open MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] {l : Rect.Size} {T : Finset (Rect.Edge l)}

theorem fix_law (ht : Fixable T) {Y : Type} [MeasurableSpace Y]
    {f : Rect.Configuration g l → Y} (hf : Measurable f)
    (hi : ∀ σ x, f (act σ x) = f x) (u : Rect.Configuration g l) :
    (Rect.prior g l μ).map f =
      (Rect.prior g l μ).map (fun x => f (WilsonCut.splice (· ∈ T) x u)) := by
  let ν := Rect.prior g l μ
  let F (v x : Rect.Configuration g l) := f (WilsonCut.splice (· ∈ T) x v)
  have hF (v) : Measurable (F v) :=
    hf.comp ((WilsonCut.splice_continuous (· ∈ T)).comp
      (continuous_id.prodMk continuous_const)).measurable
  have hall (v) : ν.map (F v) = ν.map (F 1) := by
    obtain ⟨σ,hσ⟩ := ht g.image v
    have hm := act_mp μ σ
    have he : F 1 ∘ act σ = F v := by
      funext x
      have hsplice : clip T (act σ x) = act σ (WilsonCut.splice (· ∈ T) x v) := by
        funext e
        by_cases he : e ∈ T
        · simpa only [clip, WilsonCut.splice, act, he, if_true, Pi.one_apply] using
            (hσ e he).symm
        simp [clip, WilsonCut.splice, act, he]
      exact (congrArg f hsplice).trans (hi σ _)
    exact (congrArg (fun p => ν.map p) he.symm).trans
      ((Measure.map_map (hF 1) hm.measurable).symm.trans
        (congrArg (fun m : Measure (Rect.Configuration g l) => m.map (F 1)) hm.map_eq))
  have hm := WilsonCut.resample μ (· ∈ T)
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs, ← hm.measure_preimage (hf hs).nullMeasurableSet,
    Measure.prod_apply_symm (hm.measurable (hf hs))]
  change (∫⁻ v, ν (F v ⁻¹' s) ∂ν) = ν.map (F u) s
  have he (v) : ν (F v ⁻¹' s) = ν.map (F u) s :=
    (Measure.map_apply (hF v) hs).symm.trans (congrArg (fun m : Measure Y => m s)
      ((hall v).trans (hall u).symm))
  simp [he]

theorem fix_single_measurable (ht : Fixable T) {f : Rect.Configuration g l → ℝ}
    (hf : Measurable f) (hi : ∀ σ x, f (act σ x) = f x) (u : Rect.Configuration g l) :
    (∫ x, f x ∂(Rect.prior g l μ)) =
      ∫ x, f (WilsonCut.splice (· ∈ T) x u) ∂(Rect.prior g l μ) := by
  let F (x : Rect.Configuration g l) := f (WilsonCut.splice (· ∈ T) x u)
  have hF : Measurable F := hf.comp ((WilsonCut.splice_continuous (· ∈ T)).comp
    (continuous_id.prodMk continuous_const)).measurable
  have hi' := integral_map (μ:=Rect.prior g l μ) hf.aemeasurable
    (continuous_id : Continuous (id : ℝ → ℝ)).aestronglyMeasurable
  rw [fix_law μ ht hf hi u] at hi'
  exact hi'.symm.trans (integral_map hF.aemeasurable continuous_id.aestronglyMeasurable)

theorem restrict_fix (β δ : ℝ) {l : Rect.Size} {T : Finset (Rect.Edge l)} (ht : Fixable T) :
    restrictZ μ l β δ =
    ∫ U : Rect.Configuration g l in
      {U | Rect.wilsonEnergy (clip T U) ≤ δ * Fintype.card (Rect.Site l)},
      Real.exp (-β * Rect.wilsonEnergy (clip T U)) ∂(Rect.prior g l μ) := by
  let S := {U : Rect.Configuration g l | Rect.wilsonEnergy U ≤ δ * Fintype.card (Rect.Site l)}
  let W (U : Rect.Configuration g l) := Real.exp (-β * Rect.wilsonEnergy U)
  have hs : MeasurableSet S :=
    measurableSet_le (Rect.continuous_energy g l).measurable measurable_const
  have hw : Measurable W :=
    (continuous_const.mul (Rect.continuous_energy g l)).rexp.measurable
  have hinv (σ : Rect.Site l → g.image) (U : Rect.Configuration g l) :
      S.indicator W (act σ U) = S.indicator W U := by
    simp [Set.indicator, S, W, energy]
  refine (integral_indicator hs).symm.trans
    ((fix_single_measurable μ ht (hw.indicator hs) hinv 1).trans ?_)
  have ht' : MeasurableSet (clip (g:=g) T ⁻¹' S) := (clip_cont T).measurable hs
  refine Eq.trans ?_ (integral_indicator (f:=fun U => W (clip T U)) ht')
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  exact (Set.indicator_comp_right (clip T) (s:=S) (g:=W) (x:=U)).symm

end Orbit
