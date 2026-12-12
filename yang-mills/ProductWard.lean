import TranslateWord
import ShiftDerivative

/-! Time-translation Ward identity on a finite product of fields. The same
charge test q covers the supports of every letter. -/
noncomputable section
namespace StressGap
open YangMills Filter Set
open scoped Topology

variable {H : HilbertSpace} {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

abbrev energyLabel (T : Hierarchy C) := T.toLabel 4 (T.stress timeAxis timeAxis)

def chargeVector (T : Hierarchy C) (A : WightmanTheory H T.labels)
    (q : YangMills.TestFunction) (w : Word T.labels) :
    A.fields.domain :=
  let Q := A.fields.field (energyLabel T) q
  Complex.I • (Q (A.fields.vector w) - prefixMap A w (Q A.fields.vacuum))

def Covers {L : FieldLabels} (X : Set Spacetime) (w : Word L) : Prop :=
  ∀ a ∈ w, tsupport a.2 ⊆ X

lemma common_region {L : FieldLabels} {w : Word L} (h : Local w) :
    ∃ X : Set Spacetime, IsCompact X ∧ Covers X w := by
  induction w with
  | nil => exact ⟨∅, isCompact_empty, by simp [Covers]⟩
  | cons a w ih =>
    obtain ⟨X, hx, hw⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨tsupport a.2 ∪ X, (show IsCompact (tsupport a.2) from h a List.mem_cons_self).union hx, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact subset_union_left
    · exact (hw b hb').trans subset_union_right

lemma charge_cons (T : Hierarchy C) (A : WightmanTheory H T.labels)
    (q : YangMills.TestFunction)
    (a : T.labels.carrier × YangMills.TestFunction) (w : Word T.labels)
    (dm : YangMills.TestFunction)
    (he : let Q := A.fields.field (energyLabel T) q
          let B := A.fields.field a.1 a.2
          Complex.I • (Q.comp B - B.comp Q) = A.fields.field a.1 dm) :
    chargeVector T A q (a :: w) =
      A.fields.field a.1 dm (A.fields.vector w) +
      A.fields.field a.1 a.2 (chargeVector T A q w) := by
  dsimp only at he
  unfold chargeVector
  rw [← he]
  simp only [FieldSystem.vector, prefixMap, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, map_smul, map_sub]
  module

theorem ward_product (hr : T.Reconstructed) {A : WightmanTheory H T.labels}
    (ha : A.Axioms) (hl : FixedLabels A) (W : Reconstruction.ContinuedStress T A)
    {X : Set Spacetime} {q : YangMills.TestFunction} (hQ : Window X q)
    (w : Word T.labels) (hw : Covers X w) :
    HasDerivAt (fun t => flow A t (A.fields.vector w).val)
      (chargeVector T A q w).val 0 := by
  induction w with
  | nil =>
    have hv (t : ℝ) : flow A t (A.fields.vector []).val =
        A.fields.vacuum.val := by
      rw [flow, ← A.translationCompatibility]
      exact ha.w2.vacuumInvariant _
    rw [show (fun t => flow A t (A.fields.vector []).val) =
      (fun _ => A.fields.vacuum.val) from funext hv]
    simp only [chargeVector, FieldSystem.vector, prefixMap, LinearMap.id_apply, sub_self,
      smul_zero, Submodule.coe_zero]
    exact hasDerivAt_const _ _
  | cons a w ih =>
    obtain ⟨dm, hd, he⟩ := ward_letter hr W hQ a.1 a.2 (hw a List.mem_cons_self)
    have hv := ih fun b hb => hw b (List.mem_cons_of_mem _ hb)
    rw [charge_cons T A q a w dm he]
    exact field_deriv A ha hl a.1 a.2 dm (shiftTest_continuousAt A a.2)
      (shiftTest_slope A _ _ hd) (A.fields.vector w) (chargeVector T A q w) hv

end StressGap
