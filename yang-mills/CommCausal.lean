import LocalWord
import WardLetter
import SpaceSlice
import TranslateGrowth

/-! Causal localization of a translated field commutator.
Spacetime coordinates in the published axioms put time last. -/
noncomputable section
namespace StressGap
open YangMills Set
open scoped InnerProductSpace

variable {H : HilbertSpace} {L : FieldLabels}

def comm (A : WightmanTheory H L) (ψ : H.carrier) (w : Word L) (l : L.carrier)
    (m : YangMills.TestFunction) : ℂ :=
  inner ℂ ψ ((A.fields.field l m (A.fields.vector w)).val -
    (prefixMap A w (A.fields.field l m A.fields.vacuum)).val)

def commCLM (A : WightmanTheory H L) (h : A.W1) (ψ : H.carrier) (w : Word L)
    (l : L.carrier) : YangMills.TestFunction →L[ℂ] ℂ :=
  let V : YangMills.TestFunction →L[ℂ] H.carrier :=
    ⟨A.fields.domain.subtype.comp ((A.fields.field l).flip (A.fields.vector w)),
      h.domain.tempered l (A.fields.vector w)⟩
  let U : YangMills.TestFunction →L[ℂ] H.carrier :=
    ⟨A.fields.domain.subtype.comp ((prefixMap A w).comp ((A.fields.field l).flip A.fields.vacuum)),
      slot_continuous A h w l A.fields.vacuum⟩
  (innerSL ℂ ψ).comp (V - U)

theorem commCLM_apply (A : WightmanTheory H L) (h : A.W1) (ψ : H.carrier)
    (w : Word L) (l : L.carrier) (m : YangMills.TestFunction) :
    commCLM A h ψ w l m = comm A ψ w l m := rfl

/-- Insert the time coordinate at the last index. -/
def join (z : ℝ × Space) : Spacetime := WithLp.toLp 2 (Fin.snoc z.2.ofLp z.1)

theorem time_join (z : ℝ × Space) : YangMills.time (join z) = z.1 := by
  simp only [YangMills.time, join, timeAxis, WithLp.ofLp_toLp, Fin.snoc_last]

theorem spatial_join (z : ℝ × Space) : spatial (join z) = z.2 := by
  ext i
  simp [spatial, join]

theorem continuous_join : Continuous join := by
  unfold join
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact continuous_fst
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (PiLp.continuous_apply 2 _ i).comp continuous_snd

theorem spacetime_norm_sq (y : Spacetime) :
    ‖y‖ ^ 2 = ‖spatial y‖ ^ 2 + YangMills.time y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_castSucc]
  rfl

theorem norm_join_le (z : ℝ × Space) : ‖join z‖ ≤ |z.1| + ‖z.2‖ := by
  have h := spacetime_norm_sq (join z)
  rw [spatial_join, time_join, ← sq_abs z.1] at h
  nlinarith [mul_nonneg (abs_nonneg z.1) (norm_nonneg z.2), norm_nonneg (join z),
    abs_nonneg z.1, norm_nonneg z.2]

theorem norm_spatial_le (y : Spacetime) : ‖spatial y‖ ≤ ‖y‖ := by
  nlinarith [spacetime_norm_sq y, sq_nonneg (YangMills.time y), norm_nonneg y]

theorem time_abs_le (y : Spacetime) : |YangMills.time y| ≤ ‖y‖ := by
  simpa [YangMills.time, Real.norm_eq_abs] using PiLp.norm_apply_le y timeAxis

theorem spatial_sub (p q : Spacetime) : spatial (p - q) = spatial p - spatial q := rfl

theorem time_sub (p q : Spacetime) :
    YangMills.time (p - q) = YangMills.time p - YangMills.time q := rfl

/-- The locations of the letters in a local word have a common bounded support. -/
theorem word_bound (w : Word L) (hw : Local w) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ w, ∀ q ∈ tsupport a.2, ‖q‖ ≤ R := by
  induction w with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons a w ih =>
    obtain ⟨R, hR, hr⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    obtain ⟨S, hs⟩ := (hw a (List.mem_cons_self)).isBounded.exists_norm_le
    refine ⟨max S R, hR.trans (le_max_right _ _), ?_⟩
    intro b hb q hq
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hs q hq).trans (le_max_left _ _)
    · exact (hr b hb q hq).trans (le_max_right _ _)

theorem tsupport_sub {p y : Spacetime} {f : YangMills.TestFunction}
    (hp : p ∈ tsupport (SchwartzMap.compSubConstCLM ℂ y f)) : p - y ∈ tsupport f := by
  have hm : MapsTo (fun q => q - y)
      (Function.support (SchwartzMap.compSubConstCLM ℂ y f)) (Function.support f) :=
    fun _ h => h
  exact hm.closure (continuous_id.sub continuous_const) hp

theorem spacelike_of_bound {p q : Spacetime} {s R S : ℝ} {x : Space}
    (hp : ‖p - join (s,x)‖ ≤ S) (hq : ‖q‖ ≤ R)
    (hx : |s| + 2 * (R + S) < ‖x‖) : p - q ∈ spacelike := by
  have ht : |YangMills.time (p - q)| ≤ |s| + (R + S) := by
    have hpt := (time_abs_le _).trans hp
    rw [time_sub, time_join] at hpt
    rw [time_sub]
    dsimp at hpt
    exact (abs_sub _ _).trans (by
      have htime := (time_abs_le _).trans hq
      have hadd := abs_add_le (YangMills.time p - s) s
      rw [sub_add_cancel] at hadd
      linarith)
  have hs : ‖x‖ ≤ ‖spatial (p - q)‖ + (R + S) := by
    have hps := (norm_spatial_le _).trans hp
    rw [spatial_sub, spatial_join] at hps
    have hqs := (norm_spatial_le _).trans hq
    have hpq := norm_add_le (spatial p - spatial q) (spatial q)
    rw [sub_add_cancel] at hpq
    have hpx := norm_sub_le (spatial p) (spatial p - x)
    rw [sub_sub_cancel] at hpx
    rw [spatial_sub]
    dsimp at hps
    linarith
  have hlt : |YangMills.time (p - q)| < ‖spatial (p - q)‖ := by linarith
  change YangMills.time (p - q) ^ 2 - ‖spatial (p - q)‖ ^ 2 < 0
  rw [← sq_abs]
  exact sub_neg.mpr (pow_lt_pow_left₀ hlt (abs_nonneg _) (by decide))

theorem comm_zero (A : WightmanTheory H L) (h : A.W3) (ψ : H.carrier)
    (w : Word L) (l : L.carrier) (m : YangMills.TestFunction)
    (hs : ∀ a ∈ w, FieldSystem.SpacelikeSeparated m a.2) :
    comm A ψ w l m = 0 := by
  have he : A.fields.field l m (A.fields.vector w) =
      prefixMap A w (A.fields.field l m A.fields.vacuum) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [FieldSystem.vector, h.locality _ _ _ _ (hs a List.mem_cons_self)]
      exact congrArg (A.fields.field a.1 a.2) (ih (fun b hb =>
        hs b (List.mem_cons_of_mem _ hb)))
  rw [comm, he, sub_self, inner_zero_right]

def signal (A : WightmanTheory H L) (ψ : H.carrier) (w : Word L) (l : L.carrier)
    (f : YangMills.TestFunction) (z : ℝ × Space) : ℂ :=
  comm A ψ w l (SchwartzMap.compSubConstCLM ℂ (join z) f)

theorem signal_support (A : WightmanTheory H L) (h : A.W3) (ψ : H.carrier)
    (w : Word L) (hw : Local w) (l : L.carrier) (f : YangMills.TestFunction)
    (hf : HasCompactSupport ⇑f) : ∃ r : ℝ, 0 ≤ r ∧
      ∀ s x, |s| + r < ‖x‖ → signal A ψ w l f (s, x) = 0 := by
  obtain ⟨R, hR, hr⟩ := word_bound w hw
  obtain ⟨S, hs⟩ := hf.isBounded.exists_norm_le
  refine ⟨2 * (R + max S 0), by positivity, ?_⟩
  intro s x hx
  apply comm_zero A h
  intro a ha p hp q hq
  exact spacelike_of_bound ((hs _ (tsupport_sub hp)).trans (le_max_left _ _)) (hr a ha q hq) hx

/-- A compactly smeared observable tested against an arbitrary state and
a compactly supported word gives a continuous, polynomially bounded
commutator supported in a cone enlarged by the smearing radii. -/
theorem signal_causal (A : WightmanTheory H L) (h : A.Axioms) (ψ : H.carrier)
    (w : Word L) (hw : Local w) (l : L.carrier) (f : YangMills.TestFunction)
    (hf : HasCompactSupport ⇑f) : LightCone (signal A ψ w l f) := by
  refine ⟨(commCLM A h.w1 ψ w l).continuous.comp
    ((translate_continuous f).comp continuous_join), signal_support A h.w3 ψ w hw l f hf, ?_⟩
  obtain ⟨C, d, hC, hb⟩ := translate_growth (commCLM A h.w1 ψ w l) f
  refine ⟨C, hC, d, fun s x => (hb (join (s,x))).trans ?_⟩
  rw [add_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (norm_join_le (s,x)) 1) d) hC.le

end StressGap
