import NovemberTheory
import WardIntegrable
import Excitation

/-! Trace, Ward and curvature data all come from the same hierarchy. -/
noncomputable section
namespace November
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open OMA.S_wpc_yang_mills_existence_and_mass_gap
  (HasCurvatureFieldContent HasTranslationStressTensor)
open Filter
open scoped Topology

variable {g : GaugeGroup} {C : YangMills.WilsonFamily (source g)} {T : YangMills.Hierarchy C}

def mode (m : Hierarchy.Mode) : YangMills.Hierarchy.Mode :=
  ⟨m.mass, m.spatialOrder, m.timeOrder, m.numerator, m.continuous, m.homogeneous⟩

def term (a : ℂ × Hierarchy.Track) : ℂ × YangMills.Hierarchy.Track :=
  (a.1, ⟨a.2.n, fun i => mode (a.2.modes i)⟩)

theorem wick (ts : List (ℂ × Hierarchy.Track)) :
    YangMills.Hierarchy.wickProfile (ts.map term) = Hierarchy.wickProfile ts := by
  funext r
  unfold YangMills.Hierarchy.wickProfile Hierarchy.wickProfile
  rw [List.map_map]
  rfl

theorem trace (h : T.TraceTest) : (hierarchy T).TraceTest := by
  refine ⟨h.centered, h.amplitudePositive, h.shortDistance, ?_⟩
  intro ts he
  apply h.excludes (ts.map term)
  rw [wick]
  exact he

theorem pair_separated {r : ℝ} (hr : 0 < r) :
    YangMills.Hierarchy.timePair r ∈ YangMills.WilsonFamily.separated 2 := by
  have hne : (YangMills.Hierarchy.timePair r) 0 ≠ (YangMills.Hierarchy.timePair r) 1 := by
    intro he
    have ht := congrArg YangMills.time he
    change -(r / 2) = r / 2 at ht
    linarith
  change Function.Injective (YangMills.Hierarchy.timePair r).ofLp
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hne hij).elim
  · exact (hne hij.symm).elim
  · rfl

/-- The empty Wick sum is identically zero. Linearity of the first insertion
lets us apply its exclusion if the centered trace were the zero field. -/
theorem trace_ne (h : T.TraceTest) : T.centeredTrace ≠ 0 := by
  intro hz
  apply h.excludes []
  filter_upwards [self_mem_nhdsWithin] with r hr
  let v : T.Tag := ⟨4, T.centeredTrace⟩
  obtain ⟨L, hL⟩ := h.linearInsertion (some T.selected) (YangMills.Hierarchy.timePair r)
    (pair_separated hr) (fun _ : Fin 1 => v)
  have eq : (fun _ : Fin 2 => v) = Fin.cons v (fun _ : Fin 1 => v) := by
    funext i
    fin_cases i <;> rfl
  change T.correlation (some T.selected) (fun _ : Fin 2 => v)
    (YangMills.Hierarchy.timePair r) = 0
  rw [eq, ← hL T.centeredTrace, hz, map_zero]

def coords (B : YangMills.Maxwell.Coordinates (source g)) : Maxwell.Coordinates g :=
  ⟨B.m, B.matrix, B.colors, B.traceForm, B.shell, B.shell_iff, B.rank, B.basis,
    B.rotate, B.adjoint⟩

theorem curvature {B : YangMills.Maxwell.Reference (source g)}
    (X : YangMills.ShortDistance.Coordinates B T) : HasCurvatureFieldContent (hierarchy T) :=
  ⟨coords B.toCoordinates, B.sector, B.sector_iff, fun d => ⟨X.frame 1 d⟩⟩

theorem stress (recn : T.Reconstructed) (tr : T.TraceTest) (W : T.StressWardLaws) :
    HasTranslationStressTensor (hierarchy T) := by
  refine ⟨T.stress, T.unitAtFour, T.correlation (some T.selected)
    (fun _ : Fin 1 => ⟨4, T.stressTrace⟩) 0, W.symmetric, tr.unitOperator, ?_, ?_⟩
  · exact (sub_add_cancel _ _).symm
  intro phase n f x hx χ hχ b
  refine ⟨fun a => Spectral.ward_integrable (hierarchy T) (reconstruct recn) phase
    T.stress f x hx χ hχ a b, ?_⟩
  have hf : f = Fin.cons (f 0) (fun i : Fin n => f i.succ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hf]
  exact W.translation phase x hx (f 0).2 (fun i => f i.succ) χ hχ b

end November
