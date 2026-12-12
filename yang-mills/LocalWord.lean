import CompactDensity
import Dynamics
import SchwartzComplete

/-! A low spectral projection detects a compactly smeared word.
The test-space facts used below are separate from the Wightman axioms. -/

noncomputable section
namespace StressGap

open YangMills Filter Set
open scoped Topology InnerProductSpace

variable {H : HilbertSpace} {L : FieldLabels}

theorem compact_test_dense : Dense {f : YangMills.TestFunction | HasCompactSupport ⇑f} :=
  compact_schwartz_dense

theorem test_barrelled : BarrelledSpace ℂ YangMills.TestFunction := by
  have : BaireSpace YangMills.TestFunction := schwartz_baire
  infer_instance

/-- Action of a fixed finite list of fields on the invariant domain. -/
def prefixMap (T : WightmanTheory H L) :
    Word L → T.fields.domain →ₗ[ℂ] T.fields.domain
  | [] => LinearMap.id
  | a :: w => (T.fields.field a.1 a.2).comp (prefixMap T w)

lemma prefix_vector (T : WightmanTheory H L) (u w : Word L) :
    T.fields.vector (u ++ w) = prefixMap T u (T.fields.vector w) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    exact congrArg (T.fields.field a.1 a.2) ih

/-- Move the fixed outer word to the second argument one field at a time. -/
lemma weak_slot (T : WightmanTheory H L) (h : T.W1) (u : Word L)
    (l : L.carrier) (v y : T.fields.domain) :
    Continuous (fun f : YangMills.TestFunction =>
      inner ℂ (prefixMap T u (T.fields.field l f v)).1 y.1) := by
  induction u generalizing y with
  | nil => exact (h.domain.tempered l v).inner continuous_const
  | cons a u ih =>
    simp only [prefixMap, LinearMap.comp_apply, h.adjoint a.1 a.2]
    exact ih _

/-- Continuity on one slot of a field product. Testing against the vector at the
base point already gives lower semicontinuity of the norm. -/
theorem slot_continuous
    (T : WightmanTheory H L) (h : T.W1) (u : Word L)
    (l : L.carrier) (v : T.fields.domain) :
    Continuous (fun f : YangMills.TestFunction =>
      (prefixMap T u (T.fields.field l f v)).1) := by
  have : BarrelledSpace ℂ YangMills.TestFunction := test_barrelled
  let A := (prefixMap T u).comp ((T.fields.field l).flip v)
  let V := T.fields.domain.subtype.comp A
  suffices hc : Continuous V from hc
  let p := (normSeminorm ℂ H.carrier).comp V
  have hp : LowerSemicontinuous p := by
    intro f r hr
    change r < ‖V f‖ at hr
    by_cases hneg : r < 0
    · exact Eventually.of_forall fun g => lt_of_lt_of_le hneg (norm_nonneg (V g))
    have hpos := (le_of_not_gt hneg).trans_lt hr
    have hcont : Continuous (fun g => ‖inner ℂ (V g) (V f)‖) :=
      (weak_slot T h u l v (A f)).norm
    have hl : r * ‖V f‖ < ‖inner ℂ (V f) (V f)‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), pow_two]
      exact mul_lt_mul_of_pos_right hr hpos
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hl)] with g hg
    exact (mul_lt_mul_iff_left₀ hpos).mp (hg.trans_le (norm_inner_le_norm _ _))
  have hc : Continuous (fun g => ‖V g‖) := p.continuous_of_lowerSemicontinuous hp
  apply continuous_of_tendsto_nhds_zero V
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [map_zero, norm_zero] using hc.tendsto 0

theorem compact_word
    (T : WightmanTheory H L) (h : T.W1) (P : H.Operator) (hp : P ≠ 0) :
    ∃ w : List (L.carrier × YangMills.TestFunction),
      (∀ l ∈ w, HasCompactSupport ⇑l.2) ∧ P (T.fields.vector w).1 ≠ 0 := by
  by_contra! h0
  have hword (w : Word L) (u : Word L) (hu : ∀ l ∈ u, HasCompactSupport ⇑l.2) :
      P (T.fields.vector (u ++ w)).1 = 0 := by
    induction w generalizing u with
    | nil => rw [List.append_nil]; exact h0 u hu
    | cons a w ih =>
      let φ (f : YangMills.TestFunction) :=
        P (prefixMap T u (T.fields.field a.1 f (T.fields.vector w))).1
      have hc : Continuous φ :=
        P.continuous.comp (slot_continuous T h u a.1 (T.fields.vector w))
      have hs : {f : YangMills.TestFunction | HasCompactSupport ⇑f} ⊆ {f | φ f = 0} := by
        intro f hf
        have he := ih (u ++ [(a.1, f)]) (by
          intro l hl
          rcases List.mem_append.mp hl with hl | hl
          · exact hu l hl
          · obtain rfl := List.mem_singleton.mp hl
            exact hf)
        rw [List.append_assoc, prefix_vector] at he
        exact he
      rw [prefix_vector]
      exact closure_minimal hs (isClosed_eq hc continuous_const) (compact_test_dense a.2)
  have hk : T.fields.domain ≤ LinearMap.ker P.toLinearMap := by
    rw [h.domain.cyclicVacuum, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact hword w [] (by simp)
  have hs := closure_minimal (show (T.fields.domain : Set H.carrier) ⊆
    (LinearMap.ker P.toLinearMap : Set H.carrier) from hk) P.isClosed_ker
  exact hp (ContinuousLinearMap.ext fun x => hs (h.domain.denseDomain x))

theorem total (T : WightmanTheory H L) (h : T.W1) : Total T := compact_word T h

end StressGap
