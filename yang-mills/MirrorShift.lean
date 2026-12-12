import MirrorBase
import MirrorHaar

/-! Translating the reflection plane conjugates reflection positivity.
The reference integral is invariant under permuting the sites, and the
Wilson energy is a sum over the same translated faces. -/

noncomputable section
namespace Mirror
open YangMills (GaugeGroup Directions)
open MeasureTheory
open scoped WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

private lemma shift_cont (b : Rect.Site l) : Continuous (shift (g:=g) b) :=
  continuous_pi fun e => continuous_apply (e.1+b,e.2)

private lemma shift_cancel (b : Rect.Site l) (U : Rect.Configuration g l) :
    shift b (shift (-b) U) = U := by
  funext e
  simp [shift]

private lemma shift_energy (b : Rect.Site l) (U : Rect.Configuration g l) :
    Rect.wilsonEnergy (shift b U) = Rect.wilsonEnergy U := by
  unfold Rect.wilsonEnergy
  refine Fintype.sum_equiv ((Equiv.addRight b).prodCongr (Equiv.refl Directions)) _ _ ?_
  rintro ⟨x,a⟩
  exact Rect.face_translate U x b a

private lemma shift_local {h : ℕ} {F : Rect.Configuration g l → ℝ} (hf : Local (side h) F) :
    Local agree (F ∘ shift (-(offset l h))) := by
  intro U V he
  apply hf
  unfold side
  rwa [shift_cancel, shift_cancel]

variable (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)

private lemma shift_form (h : ℕ) {F G : Rect.Configuration g l → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    form (Rect.prior g l μ) (Seam.base β) (reflect h) F G =
      form (Rect.prior g l μ) (Seam.base β) Rect.timeMirrorLinks
        (F ∘ shift (-(offset l h))) (G ∘ shift (-(offset l h))) := by
  have hm : MeasurePreserving (shift (-(offset l h))) (Rect.prior g l μ)
      (Rect.prior g l μ) := translate_mp μ _
  have hr : Continuous (reflect (g:=g) (l:=l) h) :=
    (shift_cont _).comp ((mirror_continuous g l).comp (shift_cont _))
  have hc : Continuous (fun U => Seam.base β U * (F U * G (reflect h U))) :=
    (Seam.base_cont g l β).mul (hF.mul (hG.comp hr))
  have he := integral_map (μ := Rect.prior g l μ) hm.measurable.aemeasurable
    hc.aestronglyMeasurable
  rw [hm.map_eq] at he
  unfold form
  refine he.trans ?_
  simp only [Function.comp_apply, Seam.base, shift_energy, reflect, shift_cancel]

theorem shift_rp (h : ℕ)
    (hp : RP (Rect.prior g l μ) (Seam.base β) Rect.timeMirrorLinks agree) :
    RP (Rect.prior g l μ) (Seam.base β) (reflect h) (side h) where
  cont := (shift_cont _).comp (hp.cont.comp (shift_cont _))
  symm := by
    intro F G hF hG hf hg
    rw [shift_form μ β h hF hG, shift_form μ β h hG hF]
    exact hp.symm (hF.comp (shift_cont _)) (hG.comp (shift_cont _))
      (shift_local hf) (shift_local hg)
  pos := by
    intro F hF hf
    rw [shift_form μ β h hF hF]
    exact hp.pos (hF.comp (shift_cont _)) (shift_local hf)

end Mirror
