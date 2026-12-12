import OrbitConstrain

/-! A gauge-invariant two-section state has exactly the same normalized
information and affinity on a section with any fixable set deleted. -/
noncomputable section
namespace Orbit
open MeasureTheory Slice
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

def clip (T : Finset (Rect.Edge l)) (x : Rect.Configuration g l) :=
  WilsonCut.splice (· ∈ T) x 1

def trim (T : Finset (Rect.Edge l)) (v : Rect.Configuration g l → Rect.Configuration g l → ℝ)
    (x y : Rect.Configuration g l) := v (clip T x) (clip T y)

def Invariant (v : Rect.Configuration g l → Rect.Configuration g l → ℝ) : Prop :=
  ∀ σ τ x y, v (act σ x) (act τ y) = v x y

theorem clip_cont (T : Finset (Rect.Edge l)) : Continuous (clip (g:=g) T) :=
  (WilsonCut.splice_continuous (· ∈ T)).comp (continuous_id.prodMk continuous_const)

theorem act_one (x : Rect.Configuration g l) : act 1 x = x := by
  funext e
  simp [act]

variable {T : Finset (Rect.Edge l)} {v : Rect.Configuration g l → Rect.Configuration g l → ℝ}
    {μ : Measure g.image} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hv : State (Rect.prior g l μ) v) (hi : Invariant v) (ht : Fixable T)
include hv hi

omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] hv in
theorem row_invariant (σ : Rect.Site l → g.image) (x : Rect.Configuration g l) :
    row (Rect.prior g l μ) v (act σ x) = row (Rect.prior g l μ) v x := by
  have he (y) : v (act σ x) y = v x y := by simpa only [act_one] using hi σ 1 x y
  simp only [row,he]

include ht

theorem trim_state : State (Rect.prior g l μ) (trim T v) := by
  have hc : Continuous (Function.uncurry (trim T v)) :=
    hv.cont.comp (((clip_cont T).comp continuous_fst).prodMk ((clip_cont T).comp continuous_snd))
  refine ⟨hc,fun x y => hv.pos _ _, fun x y => hv.symm _ _, ?_⟩
  have he := fix_integral μ ht (joint_cont hv)
    (fun σ τ z => congrArg (· ^ 2) (hi σ τ z.1 z.2)) (1,1)
  rw [joint_norm hv] at he
  rw [he]
  exact (integral_prod _ (compact_int (μ := law (Rect.Edge l) μ) (hc.pow 2))).symm

theorem trim_row (x : Rect.Configuration g l) :
    row (Rect.prior g l μ) (trim T v) x = row (Rect.prior g l μ) v (clip T x) := by
  have hh (σ : Rect.Site l → g.image) y : v (clip T x) (act σ y) = v (clip T x) y := by
    simpa only [act_one] using hi 1 σ (clip T x) y
  have he := fix_single μ ht (f := fun y => (v (clip T x) y)^2)
    ((section_cont hv _).pow 2) (fun σ y => congrArg (· ^ 2) (hh σ y)) 1
  exact congrArg Real.sqrt he.symm

theorem trim_info : info (Rect.prior g l μ) (trim T v) = info (Rect.prior g l μ) v := by
  let ν := Rect.prior g l μ
  let F (z : Pair (Rect.Edge l) g.image) := joint v z * contrast ν v z
  have hc : Continuous F := (joint_cont hv).mul (contrast_cont hv)
  have ha (σ τ z) : F (move σ τ z) = F z := by
    simp only [F,move,joint,contrast,hi σ τ,ν,row_invariant (μ:=μ) hi]
  refine Eq.trans ?_ (fix_integral μ ht hc ha (1,1)).symm
  unfold info
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [contrast,trim_row hv hi ht]
  rfl

theorem trim_affinity :
    affinity (Rect.prior g l μ) (trim T v) = affinity (Rect.prior g l μ) v := by
  let ν := Rect.prior g l μ
  let F (z : Pair (Rect.Edge l) g.image) := v z.1 z.2 * row ν v z.1 * row ν v z.2
  have hc : Continuous F :=
    (hv.cont.mul ((row_cont hv).comp continuous_fst)).mul ((row_cont hv).comp continuous_snd)
  have ha (σ τ z) : F (move σ τ z) = F z := by
    simp only [F,move,hi σ τ,ν,row_invariant (μ:=μ) hi]
  let w := trim T v
  have hw := trim_state hv hi ht
  let G (z : Pair (Rect.Edge l) g.image) := w z.1 z.2 * row ν w z.1 * row ν w z.2
  have hg : Continuous G :=
    (hw.cont.mul ((row_cont hw).comp continuous_fst)).mul ((row_cont hw).comp continuous_snd)
  refine Eq.trans (integral_prod G (compact_int (μ:=ν.prod ν) hg)).symm ?_
  refine Eq.trans ?_ (integral_prod F (compact_int (μ:=ν.prod ν) hc))
  rw [fix_integral μ ht hc ha (1,1)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [G,w,ν,trim_row hv hi ht]
  rfl

end Orbit
