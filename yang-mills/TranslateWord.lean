import ProductFlow

/-! Compactly smeared words remain compactly smeared under pure translations.
A vanishing derivative at zero on this class suffices for a full lower gap. -/
noncomputable section
namespace StressGap
open YangMills Filter Set
open scoped Topology

variable {H : HilbertSpace} {L : FieldLabels}

theorem compact_shift (A : WightmanTheory H L) (t : ℝ) (m : YangMills.TestFunction)
    (hm : HasCompactSupport ⇑m) : HasCompactSupport ⇑(shiftTest A t m) := by
  have hc := (show IsCompact (tsupport m) from hm).image
    (continuous_id.add (continuous_const (y := along t)))
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  refine closure_minimal ?_ hc.isClosed
  intro x hx
  change shiftTest A t m x ≠ 0 at hx
  rw [shiftTest_apply] at hx
  exact ⟨x - along t, subset_closure (show x - along t ∈ Function.support m from hx),
    sub_add_cancel _ _⟩

theorem move_word (A : WightmanTheory H L) (hw : A.W2) (hl : FixedLabels A)
    (w : Word L) (hc : Local w) (t : ℝ) :
    ∃ w' : Word L, Local w' ∧ (A.fields.vector w').val = flow A t (A.fields.vector w).val := by
  induction w with
  | nil =>
    refine ⟨[], by simp [Local], ?_⟩
    rw [flow, ← A.translationCompatibility]
    exact (hw.vacuumInvariant _).symm
  | cons a w ih =>
    have hw' : Local w := fun b hb => hc b (List.mem_cons_of_mem _ hb)
    obtain ⟨u, hu, he⟩ := ih hw'
    refine ⟨(a.1, shiftTest A t a.2) :: u, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact compact_shift A t a.2 (hc a (List.mem_cons_self))
      · exact hu b hb'
    rw [FieldSystem.vector, FieldSystem.vector, flow_covariance A hw hl]
    exact congrArg (fun z => (A.fields.field a.1 (shiftTest A t a.2) z).val) (Subtype.ext he)

theorem low_zero_at_origin (A : WightmanTheory H L) (h : A.Axioms) (hl : FixedLabels A) {d : ℝ}
    (hz : ∀ ψ : H.carrier, ∀ w : Word L, Local w →
      HasDerivAt (orbit A (low A d ψ) w) 0 0) :
    low A d = 0 := by
  apply low_zero A h.w0 (total A h.w1)
  intro ψ w hw t
  obtain ⟨u, hu, he⟩ := move_word A h.w2 hl w hw t
  have hd := hz ψ u hu
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  simp only [orbit, zero_add, he, ← flow_add, add_comm t] at hd ⊢
  exact hd

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem fixed_selected (P : Reconstruction.Phases T) : FixedLabels T.theory := by
  have ht := (P.source T.selected).translations
  rw [P.selectedTheory] at ht
  exact ht

theorem ward_selected (P : Reconstruction.Phases T) :
    Reconstruction.ContinuedStress T T.theory := by
  have ht := P.continuedStress T.selected
  rw [P.selectedTheory] at ht
  exact ht

end StressGap
