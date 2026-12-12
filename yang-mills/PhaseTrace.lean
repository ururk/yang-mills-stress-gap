import FieldTransfer
import ApproxIdentity

/-! # Changing the vacuum used to center the stress trace

The one-point tube has no time-order restriction. Taking its height zero
in the boundary identity gives an ordinary continuous function. Translation
invariance and a compact approximate identity show that this function is
constant and recover the subtraction coefficient in each vacuum. -/
noncomputable section
namespace PhaseChoice
open YangMills YangMills.Reconstruction StressGap MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

def center (T : Hierarchy C) (i : T.Character) : T.Field 4 :=
  T.stressTrace - T.correlation (some i) (fun _ : Fin 1 => ⟨4,T.stressTrace⟩) 0 • T.unitAtFour

def pair (T : Hierarchy C) (i : T.Character) (r : ℝ) : ℂ :=
  T.correlation (some i) (fun _ : Fin 2 => ⟨4,center T i⟩) (Hierarchy.timePair r)

private def single : Spacetime ≃ₗᵢ[ℝ] Points 1 where
  toFun x := WithLp.toLp 2 (fun _ => x)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext j; fin_cases j; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp
    rfl

private lemma one_order {β : Type*} [Preorder β] (f : Fin 1 → β) : StrictMono f :=
  fun _ _ h => (by omega : False).elim

section OnePoint
variable {i : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (S : PhaseSource T i H A) (l : T.labels.carrier)

private def reading (y : Spacetime) : ℂ :=
  S.wave 1 (fun _ => (YangMills.time y : ℂ)) (fun _ => spatial y) (fun _ => l)

private theorem reading_cont : Continuous (reading S l) := by
  have ht : Continuous YangMills.time := PiLp.continuous_apply 2 _ timeAxis
  have hs : Continuous spatial := (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
    (continuous_pi fun j => PiLp.continuous_apply 2 _ j.castSucc)
  exact (S.continuous 1 (fun _ => l)).comp_continuous
    ((continuous_pi fun _ => Complex.continuous_ofReal.comp ht).prodMk
      (continuous_pi fun _ => hs)) (fun _ => ⟨one_order _, mem_univ _⟩)

private theorem one_point (f : YangMills.TestFunction) :
    inner ℂ A.fields.vacuum.val (A.fields.field l f A.fields.vacuum).val =
      ∫ y, reading S l y * f y := by
  obtain ⟨t, ht, hs⟩ := S.tensor 1 (fun _ => l) (fun _ => f)
  have hb := S.boundary 1 (fun _ => l) (fun _ => 0) (one_order _) t
  have he (r : ℝ) : (∫ x : Points 1, S.wave 1 (Hierarchy.complexShift r (fun _ => 0) x)
      (Hierarchy.spatialPoints x) (fun _ => l) * t x) = ∫ y, reading S l y * f y := by
    rw [← single.measurePreserving.integral_comp single.toHomeomorph.measurableEmbedding
      (fun x => S.wave 1 (Hierarchy.complexShift r (fun _ => 0) x)
        (Hierarchy.spatialPoints x) (fun _ => l) * t x)]
    apply integral_congr_ae
    filter_upwards with y
    have hz : Hierarchy.complexShift r (fun _ => 0) (single y) =
        (fun _ : Fin 1 => (YangMills.time y : ℂ)) := by
      funext j
      simp only [Hierarchy.complexShift, mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
      rfl
    simp only [ht, Hierarchy.tensorTest, Fin.prod_univ_one, hz]
    rfl
  rw [hs] at hb
  exact tendsto_nhds_unique hb (tendsto_const_nhds.congr' (Eventually.of_forall fun r =>
    (he r).symm))

private theorem shift_invariant (f : YangMills.TestFunction) (x : Spacetime) :
    (∫ y, reading S l (y+x) * f y) = ∫ y, reading S l y * f y := by
  have h : (∫ y, reading S l y * SchwartzMap.compSubConstCLM ℂ x f y) =
      ∫ y, reading S l (y+x) * f y := by
    rw [← integral_add_right_eq_self
      (fun y => reading S l y * SchwartzMap.compSubConstCLM ℂ x f y) x]
    simp only [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right]
  rw [← h, ← one_point, ← one_point, field_vacuum A S.axioms.w2 S.translations, tr_flip,
    ← A.translationCompatibility, S.axioms.w2.vacuumInvariant]

private theorem read_limit (x : Spacetime) :
    Tendsto (fun k => ∫ y, reading S l (y+x) ∂WilsonPair.sigma k) atTop (𝓝 (reading S l x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    ((reading_cont S l).continuousAt (x := x)) (ε/2) (half_pos hε)
  filter_upwards [WilsonPair.sigma_shrink δ hδ] with k hk
  have hf : ∀ᵐ y ∂WilsonPair.sigma k, ‖reading S l (y+x) - reading S l x‖ ≤ ε/2 := by
    filter_upwards [hk] with y hy
    rw [← dist_eq_norm]
    exact (hd (by simpa [dist_eq_norm] using hy)).le
  have hi : Integrable (fun y => reading S l (y+x) - reading S l x) (WilsonPair.sigma k) :=
    (integrable_const (ε/2)).mono' (((reading_cont S l).comp
      (continuous_id.add continuous_const)).sub continuous_const).aestronglyMeasurable hf
  have hb := norm_integral_le_of_norm_le_const hf
  have hi' : Integrable (fun y => reading S l (y+x)) (WilsonPair.sigma k) := by
    simp_rw [sub_eq_add_neg] at hi
    exact integrable_add_const_iff.mp hi
  rw [integral_sub hi' (integrable_const _)] at hb
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (by simpa using hb) (half_lt_self hε)

private theorem reading_eq (x : Spacetime) : reading S l x = reading S l 0 := by
  refine tendsto_nhds_unique (read_limit S l x) ((read_limit S l 0).congr' ?_)
  filter_upwards with k
  rw [WilsonPair.sigma_integral, WilsonPair.sigma_integral]
  simp_rw [add_zero, mul_comm (WilsonPair.b k _)]
  exact (shift_invariant S l _ _).symm

include S in
theorem expectation (u : T.Tag) (f : YangMills.TestFunction) :
    inner ℂ A.fields.vacuum.val (A.fields.field (T.toLabel u.1 u.2) f A.fields.vacuum).val =
      T.correlation (some i) (fun _ : Fin 1 => u) 0 * ∫ y, f y := by
  rw [one_point S, ← S.euclidean 1 (fun _ => u) 0 (one_order _)]
  have he : reading S (T.toLabel u.1 u.2) 0 =
      S.wave 1 (Hierarchy.imaginaryTimes 0) (Hierarchy.spatialPoints 0)
        (fun _ => T.toLabel u.1 u.2) := by
    have hz : Hierarchy.imaginaryTimes (0 : Points 1) =
        (fun _ : Fin 1 => (YangMills.time 0 : ℂ)) := by
      funext j
      simp [Hierarchy.imaginaryTimes, YangMills.time]
    rw [hz]
    rfl
  simp_rw [reading_eq S, he]
  rw [integral_const_mul]

end OnePoint

theorem centered (P : Reconstruction.Phases T) (i : T.Character) (f : YangMills.TestFunction) :
    inner ℂ (P.phaseTheory i).2.fields.vacuum.val
      ((P.phaseTheory i).2.fields.field (T.toLabel 4 (center T i)) f
        (P.phaseTheory i).2.fields.vacuum).val = 0 := by
  have hv := (P.source i).axioms.w1.domain.normalizedVacuum
  have he := expectation (P.source i) ⟨4,T.stressTrace⟩ f
  dsimp only at he
  simp only [center, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    (P.source i).unitOperator, LinearMap.id_apply, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, inner_sub_right, inner_smul_right, he,
    inner_self_eq_norm_sq_to_K, hv, one_pow, RCLike.ofReal_one, mul_one, sub_self]

private lemma pair_scale (r : ℝ) :
    Hierarchy.timePair r = r • Hierarchy.timePair 1 := by
  ext j a
  fin_cases j <;> fin_cases a
  · change 0 = r * 0; ring
  · change 0 = r * 0; ring
  · change 0 = r * 0; ring
  · change -(r / 2) = r * -(1/2); ring
  · change 0 = r * 0; ring
  · change 0 = r * 0; ring
  · change 0 = r * 0; ring
  · change r / 2 = r * (1/2); ring

private lemma pair_separated {r : ℝ} (hr : 0 < r) :
    Hierarchy.timePair r ∈ WilsonFamily.separated 2 := by
  have hne : (Hierarchy.timePair r) 0 ≠ (Hierarchy.timePair r) 1 := by
    intro he
    have ht := congrArg YangMills.time he
    change -(r / 2) = r / 2 at ht
    linarith
  change Function.Injective (Hierarchy.timePair r).ofLp
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hne hij).elim
  · exact (hne hij.symm).elim
  · rfl

private def scale (r : ℝ) : ℝ := r^8 * (Real.log r⁻¹)^2

private lemma log_weight (a : ℝ) (ha : 0 < a) :
    Tendsto (fun r : ℝ => (Real.log r⁻¹)^2 * r^a) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (half_pos ha)).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [mul_pow, ← Real.rpow_mul_natCast hr.le, Real.log_inv, neg_sq]
  norm_num

private lemma scale_zero : Tendsto scale (𝓝[>] 0) (𝓝 0) := by
  unfold scale
  simpa only [Real.rpow_natCast, mul_comm] using
    log_weight ((8 : ℕ) : ℝ) (by positivity)

/-- The measured phase error has a positive power of radius to spare after
multiplication by the anomaly's squared logarithm. -/
private lemma phase_change (hb : FixedFields.PhaseBound T) (i : T.Character) :
    Tendsto (fun r => scale r • (T.correlation (some i)
      (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩) (Hierarchy.timePair r) - T.traceTwo r))
      (𝓝[>] 0) (𝓝 0) := by
  let a : Fin 2 → T.Tag := fun _ => ⟨4,T.centeredTrace⟩
  have he := hb 2 a {Hierarchy.timePair 1} (isCompact_singleton)
    (singleton_subset_iff.mpr (pair_separated zero_lt_one)) (1/2) (by norm_num)
  have hsum : ∑ j, (a j).1 = 8 := by simp [a]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hh := (log_weight (1-1/2) (by norm_num)).mul_const 2
  rw [zero_mul] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [he] with r hr
  have h := hr (Hierarchy.timePair 1) (mem_singleton _) (some i) (some T.selected)
  rw [hsum, ← pair_scale] at h
  unfold scale Hierarchy.traceTwo
  rw [mul_comm (r^8), mul_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

private def two (T : Hierarchy C) (i : T.Character) (x : Points 2) (a b : T.Field 4) :=
  T.correlation (some i)
    (Fin.cons (⟨4,a⟩ : T.Tag) (fun _ : Fin 1 => (⟨4,b⟩ : T.Tag))) x

private lemma two_self (i : T.Character) (x : Points 2) (a : T.Field 4) :
    two T i x a a = T.correlation (some i) (fun _ : Fin 2 => ⟨4,a⟩) x := by
  unfold two
  congr 1
  funext j
  fin_cases j <;> rfl

private def flipPair (x : Points 2) : Points 2 :=
  WithLp.toLp 2 (x.ofLp ∘ Equiv.swap 0 1)

private lemma two_swap (hr : T.Reconstructed) (i : T.Character) (x : Points 2)
    (hx : x ∈ WilsonFamily.separated 2) (a b : T.Field 4) :
    two T i x a b = two T i (flipPair x) b a := by
  unfold two
  rw [← hr.permutation _ _ _ hx (Equiv.swap 0 1)]
  have he : (Fin.cons (⟨4,a⟩ : T.Tag) (fun _ : Fin 1 => (⟨4,b⟩ : T.Tag))) ∘
      Equiv.swap 0 1 = (Fin.cons (⟨4,b⟩ : T.Tag) (fun _ : Fin 1 => (⟨4,a⟩ : T.Tag))) := by
    funext j
    fin_cases j <;> simp
  rw [he]
  rfl

private def one (T : Hierarchy C) (i : T.Character) (b : T.Field 4) (x : Points 2) :=
  T.correlation (some i) (fun _ : Fin 1 => ⟨4,b⟩) (WithLp.toLp 2 (fun j : Fin 1 => x j.succ))

private lemma one_cont (hr : T.Reconstructed) (i : T.Character) (b : T.Field 4) :
    Continuous (one T i b) := by
  have hc : Continuous (T.correlation (some i) (fun _ : Fin 1 => ⟨4,b⟩)) :=
    continuousOn_univ.mp ((hr.smooth _ _).continuousOn.mono
      (fun _ _ => show Function.Injective _ from fun _ _ _ => Subsingleton.elim _ _))
  exact hc.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => PiLp.continuous_apply 2 _ j.succ))

private def delta (T : Hierarchy C) (i : T.Character) : ℂ :=
  T.correlation (some T.selected) (fun _ : Fin 1 => ⟨4,T.stressTrace⟩) 0 -
    T.correlation (some i) (fun _ : Fin 1 => ⟨4,T.stressTrace⟩) 0

private lemma two_change (ht : T.TraceTest) (i : T.Character) (x : Points 2)
    (hx : x ∈ WilsonFamily.separated 2) (b : T.Field 4) :
    two T i x (center T i) b = two T i x T.centeredTrace b + delta T i * one T i b x := by
  obtain ⟨L,hL⟩ := ht.linearInsertion (some i) x hx (fun _ : Fin 1 => ⟨4,b⟩)
  have he : center T i = T.centeredTrace + delta T i • T.unitAtFour := by
    unfold center Hierarchy.centeredTrace delta
    module
  unfold two one
  rw [he, ← hL, map_add, map_smul, hL, hL, ht.unitInsertion _ x hx, smul_eq_mul]

private lemma change_error (hr : T.Reconstructed) (ht : T.TraceTest) (i : T.Character) :
    Tendsto (fun r => scale r • (pair T i r - T.correlation (some i)
      (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩) (Hierarchy.timePair r))) (𝓝[>] 0) (𝓝 0) := by
  let G (x : Points 2) := delta T i * one T i (center T i) x +
    delta T i * one T i T.centeredTrace (flipPair x)
  have hf : Continuous flipPair := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => PiLp.continuous_apply 2 _ (Equiv.swap 0 1 j))
  have hc : Continuous G :=
    (continuous_const.mul (one_cont hr i _)).add
      (continuous_const.mul ((one_cont hr i _).comp hf))
  have hp : Continuous Hierarchy.timePair := by
    rw [show Hierarchy.timePair = (fun r : ℝ => r • Hierarchy.timePair 1) from funext pair_scale]
    exact continuous_id.smul continuous_const
  have hg := ((hc.comp hp).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hs := scale_zero.smul hg
  rw [zero_smul] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r h
  have hx := pair_separated (show 0 < r from h)
  have hflip : flipPair (Hierarchy.timePair r) ∈ WilsonFamily.separated 2 :=
    (show Function.Injective (Hierarchy.timePair r).ofLp from hx).comp (Equiv.swap 0 1).injective
  apply congrArg (scale r • ·)
  unfold pair
  rw [← two_self, ← two_self, two_change ht i _ hx, two_swap hr i _ hx,
    two_change ht i _ hflip, two_swap hr i _ hx]
  unfold G Function.comp
  ring

/-- The vacuum subtraction does not affect the limiting trace anomaly. -/
theorem shortDistance (hr : T.Reconstructed) (ht : T.TraceTest)
    (_P : Reconstruction.Phases T) (hb : FixedFields.PhaseBound T) (i : T.Character) :
    Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • pair T i r)
      (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ)) := by
  have hs := ((change_error hr ht i).add (phase_change hb i)).add ht.shortDistance
  rw [zero_add, zero_add] at hs
  refine hs.congr' ?_
  filter_upwards with r
  simp only [scale, smul_sub, sub_add_sub_cancel, sub_add_cancel]

theorem center_ne (hr : T.Reconstructed) (ht : T.TraceTest)
    (P : Reconstruction.Phases T) (hb : FixedFields.PhaseBound T) (i : T.Character) :
    center T i ≠ 0 := by
  intro hz
  have he := shortDistance hr ht P hb i
  have h0 : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • pair T i r)
      (𝓝[>] 0) (𝓝 (0:ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r h
    obtain ⟨L,hL⟩ := ht.linearInsertion (some i) _ (pair_separated (show 0 < r from h))
      (fun _ : Fin 1 => ⟨4,center T i⟩)
    have hp : pair T i r = 0 := by
      rw [pair, ← two_self, two, ← hL (center T i), hz, map_zero]
    rw [hp, smul_zero]
  exact (Complex.ofReal_ne_zero.mpr ht.amplitudePositive.ne') (tendsto_nhds_unique he h0)

end PhaseChoice
