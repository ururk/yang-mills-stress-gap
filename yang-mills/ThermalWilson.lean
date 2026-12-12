import ThermalDensity
import ThermalInsertion
import ThermalPositions
import ThermalLimit

/-! Exact transfer representation of two and four marks at fixed
physical positions, with the same unmarked kernel for all tokens. -/
noncomputable section
namespace WilsonStrip
open WilsonCut YangMills YangMills.Wilson Thermal Filter MeasureTheory
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

abbrev law (C : WilsonFamily g) (N p : ℕ) :=
  prior g (C.period p * C.denominator N) C.haar

abbrev halfWeight (C : WilsonFamily g) (N p : ℕ) :=
  boltz g (C.period p * C.denominator N) (C.denominator N).val (C.beta N p)

def empty (C : WilsonFamily g) (N p : ℕ) :=
  let _ := C.probability
  strip (law C N p) (halfWeight C N p) 1

def marked (C : WilsonFamily g) (hr : WilsonRegularity C) (v : C.Token) (N p : ℕ) :=
  let _ := C.probability
  strip (law C N p) (halfWeight C N p) (mark C hr v N p)

theorem represents (L : WilsonData B C) {v : C.Token} (hv : WilsonPair.Reflected C v) :
    ∀ᶠ N : ℕ in atTop, ∀ p H : ℕ, (C.period p).val = 2*H → 4 ≤ H →
      Represents (law C N p) (empty C N p) (marked C L.regular v N p) H
        (fun j => corr C v N p (2*j)) (four C v N p) := by
  let := C.probability
  let := C.invariantHaar
  filter_upwards [insert_eq L v,mark_symm L.regular hv] with N hi hm
  intro p H hp hH
  have : NeZero H := ⟨by omega⟩
  let d := (C.denominator N).val
  have hd : 0 < d := (C.denominator N).property
  have hl : (C.period p * C.denominator N).val = 2*H*d := by rw [PNat.mul_coe,hp]
  have even : Even (C.period p).val := by rw [hp]; exact even_two.mul_right _
  have hin := hi p H (by omega) hl
  have hZ := partition_eq C.haar d hd hl (by omega) (C.beta N p)
  refine ⟨strip_pos (law C N p) (halfWeight C N p),
    strip_symm (law C N p) (halfWeight C N p) (mark C L.regular v N p) (hm p even),?_,?_⟩
  · intro j hj hjH
    dsimp only [empty,marked]
    rw [pair_rotate _ _ _ _ _ hj hjH,hZ]
    let f (U : Configuration g (C.period p * C.denominator N)) :=
      ∏ i : Fin 2, C.insertion N p v (if i = 0 then 0 else tick C N p (2*j)) U
    have hf : Continuous f := continuous_finsetProd _ fun _ _ => L.regular.continuous _ _ _ _
    refine evaluate C.haar d hd hl (by omega) (C.beta N p)
      (fun i => if i.val = 0 ∨ i.val = j then mark C L.regular v N p else 1) f hf ?_
    intro z
    unfold f
    rw [← two_marks v N p H j hj hjH]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hin]
    split <;> rfl
  dsimp only [empty,marked]
  rw [four_rotate _ _ _ _ hH,hZ]
  let f (U : Configuration g (C.period p * C.denominator N)) :=
    ∏ i : Fin 4, C.insertion N p v (tick C N p (2*i.val)) U
  have hf : Continuous f := continuous_finsetProd _ fun _ _ => L.regular.continuous _ _ _ _
  refine evaluate C.haar d hd hl (by omega) (C.beta N p)
    (fun i => if i.val < 4 then mark C L.regular v N p else 1) f hf ?_
  intro z
  unfold f
  rw [← four_marks v N p H hH]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hin]
  split <;> rfl

/-- This test has no insertion or field label. All three temporal
lengths use precisely the same spatial cross-section and bare coupling. -/
def Condition (C : WilsonFamily g) (N p : ℕ) (q : ℝ) : Prop :=
  Test (law C N p) (empty C N p) ((C.period p).val / 2) q

theorem controls (L : WilsonData B C) {v : C.Token} (hv : WilsonPair.Reflected C v)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, Even (C.period p).val →
      Condition C N p q → Control C v q N p := by
  let := C.probability
  filter_upwards [represents L hv] with N hN
  intro p hp ht n hn h
  have he : (C.period p).val = 2 * ((C.period p).val / 2) :=
    (Nat.mul_div_cancel' (even_iff_two_dvd.mp hp)).symm
  have hu := normalized _ (hN p _ he (by omega)) hn h hq hq' ht
  simpa only [curvature, delta, show 2*(n+1) = 2*n+2 by omega,
    show 2*(n+2) = 2*n+4 by omega] using hu

end WilsonStrip
