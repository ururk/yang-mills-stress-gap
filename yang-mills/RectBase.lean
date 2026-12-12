import CutCompact

/-! Wilson plaquettes on a rectangular periodic lattice. A constant size
function specializes the definitions to the original cubic lattice. -/
noncomputable section
namespace Rect
open YangMills (Axis GaugeGroup Directions timeAxis)
open MeasureTheory
open scoped WilsonCut Matrix.Norms.Frobenius

abbrev Size := Axis → ℕ+
abbrev Site (l : Size) := (a : Axis) → ZMod (l a).val
abbrev Configuration (g : GaugeGroup) (l : Size) := (Site l × Axis) → g.image

variable {g : GaugeGroup} {l : Size}

def plaquette (U : Configuration g l) (x : Site l) (i j : Axis) : g.image :=
  U (x,i) * (U (x + Pi.single i 1,j) *
    ((U (x + Pi.single j 1,i))⁻¹ * (U (x,j))⁻¹))

def wilsonEnergy (U : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions,
    (1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n+1 : ℕ) : ℝ))

abbrev prior (g : GaugeGroup) (l : Size) (μ : Measure g.image) : Measure (Configuration g l) :=
  Measure.pi fun _ => μ

def normalizer (μ : Measure g.image) (l : Size) (β : ℝ) :=
  ∫ U : Configuration g l, Real.exp (-β * wilsonEnergy U) ∂prior g l μ

def timeMirror (x : Site l) : Site l :=
  fun i => if i = timeAxis then -x i else x i

def timeMirrorLinks (U : Configuration g l) : Configuration g l :=
  fun e => if e.2 = timeAxis
    then (U (timeMirror e.1 - Pi.single e.2 1, e.2))⁻¹
    else U (timeMirror e.1, e.2)

theorem continuous_energy (g : GaugeGroup) (l : Size) :
    Continuous (wilsonEnergy (g:=g) (l:=l)) := by
  unfold wilsonEnergy
  refine continuous_finsetSum _ fun p _ => ?_
  have hp : Continuous (fun U : Configuration g l =>
      plaquette U p.1 p.2.val.1 p.2.val.2) := by
    unfold plaquette
    fun_prop
  have hm := hp.subtype_val.subtype_val
  exact continuous_const.sub ((Complex.continuous_re.comp hm.matrix_trace).div_const _)

end Rect
