import CountStatic
import CountBoundary

/-! The two-point function of a spatial first difference of the physical
energy density. All four terms are at strictly separated times. -/
noncomputable section
namespace Count
open YangMills YangMills.Reconstruction WilsonPair MeasureTheory Filter
open scoped Topology InnerProductSpace

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

def point (T : Hierarchy C) (i : Option T.Character) (r s : ℝ) (j : ℕ) :=
  T.correlation i (fun _ : Fin 2 => density T) (pair j + offset r s)

def response (T : Hierarchy C) (i : Option T.Character) (r : ℝ) (j : ℕ) :=
  (point T i 0 0 j - point T i 0 r j) - (point T i r 0 j - point T i r r j)

def second (T : Hierarchy C) (i : Option T.Character) (r : ℝ) (j : ℕ) :=
  (diff (response T i r) j).re

theorem difference_laplace (P : Phases T) (i : T.Character) (r : ℝ) :
    let A := (P.phaseTheory i).2
    LaplaceLimit (fun k => A.energyMomentum.diagonal
      (step A (xAt r) (phaseEnergy T (P.phaseTheory i) (b k)))) (response T (some i) r) := by
  let A := (P.phaseTheory i).2
  let S := P.source i
  let v (k : ℕ) := phaseEnergy T (P.phaseTheory i) (b k)
  let F (x y : ℝ) (k : ℕ) := smearedWave S (density T) (rhoAt x y k)
  let G (k : ℕ) := fun z => (F 0 0 k z - F 0 r k z) - (F r 0 k z - F r r k z)
  have hd (x y) (k : ℕ) : DifferentiableOn ℂ (F x y k) upper :=
    smearedWave_diff S (density T) _
  have dg (k) : DifferentiableOn ℂ (G k) upper :=
    ((hd 0 0 k).sub (hd 0 r k)).sub ((hd r 0 k).sub (hd r r k))
  have hg (k : ℕ) (t : ℝ) : Tendsto (G k) (𝓝[upper] (t : ℂ))
      (𝓝 (inner ℂ (step A (xAt r) (v k))
        (A.translations.operator (EuclideanSpace.single timeAxis t) (step A (xAt r) (v k))))) := by
    have h := ((energy_boundary S 0 0 k t).sub (energy_boundary S 0 r k t)).sub
      ((energy_boundary S r 0 k t).sub (energy_boundary S r r k t))
    have he : xAt 0 = 0 := by simp [xAt]
    simp only [he] at h
    convert h using 2
    simp only [A,v,step,sub_apply,ContinuousLinearMap.id_apply,map_sub,inner_sub_left,inner_sub_right,
      (P.phaseTheory i).2.translations.identity]
    ring
  refine ⟨fun _ => inferInstance,fun _ => diagonal_nonnegative_energy S.axioms.w0 _,?_⟩
  intro j
  have he (k : ℕ) := laplace_of_tendsto S.axioms.w0 (step A (xAt r) (v k)) (dg k) (hg k) j
  change Tendsto (fun k => laplacePair (A.energyMomentum.diagonal (step A (xAt r) (v k))) j)
    atTop (𝓝 (response T (some i) r j).re)
  suffices h : Tendsto (fun k => (G k (imaginarySample j)).re) atTop
      (𝓝 (response T (some i) r j).re) from h.congr (fun k => (he k).symm)
  simp only [G,F,response,point,Complex.sub_re]
  exact ((sample_limit S 0 0 j).sub (sample_limit S 0 r j)).sub
    ((sample_limit S r 0 j).sub (sample_limit S r r j))

end Count
