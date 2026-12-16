import ChessMoment
import OrbitFlat

/-! Joint upper tails for the Wilson law. Distinct plaquettes can have
the same anchor. Summing their costs there retains the full exponent
in the number of plaquettes while paying the site price only once. -/
noncomputable section
namespace Chess
open MeasureTheory Filter Finset
open YangMills (GaugeGroup Directions)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

def siteEvent (δ : ℝ) (S : Finset (Rect.Site l)) : Set (Rect.Configuration g l) :=
  {U | ∀ x ∈ S, ∃ d : Directions, δ ≤ Seam.observable (x,d) U}

def faceEvent (δ : ℝ) (S : Finset (Seam.Face l)) : Set (Rect.Configuration g l) :=
  {U | ∀ p ∈ S, δ ≤ Seam.observable p U}

theorem siteEvent_closed (g : GaugeGroup) (δ : ℝ) (S : Finset (Rect.Site l)) :
    IsClosed (siteEvent (g:=g) δ S) := by
  simp only [siteEvent,Set.ofPred_forall,Set.ofPred_exists]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iUnion_of_finite fun d =>
    isClosed_le continuous_const (Seam.observable_cont g (x,d))

theorem faceEvent_closed (g : GaugeGroup) (δ : ℝ) (S : Finset (Seam.Face l)) :
    IsClosed (faceEvent (g:=g) δ S) := by
  simp only [faceEvent,Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le continuous_const (Seam.observable_cont g p)

variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

private theorem tail {β : ℝ} (hb : 0 ≤ β) (hl : ∀ a, Even (l a).val)
    (S : Finset (Rect.Site l)) (m : ℕ) (hm : S.card ≤ m) (δ : ℝ)
    {E : Set (Rect.Configuration g l)} (he : IsClosed E)
    (hs : ∀ U ∈ E, (m:ℝ) * δ ≤ ∑ x ∈ S, cell x U) :
    Orbit.expect μ β (E.indicator (fun _ => (1:ℝ))) ≤
      Real.exp (price μ β l - β / 16 * δ)^m := by
  let W (U : Rect.Configuration g l) := Real.exp (-β * Rect.wilsonEnergy U)
  let c := Real.exp (-(β / 16) * ((m:ℝ) * δ))
  have hw : Continuous W := (continuous_const.mul (Rect.continuous_energy g l)).rexp
  have hi : Integrable (fun U => W U * ∏ x ∈ S, high β 0 x U) (Rect.prior g l μ) :=
    Slice.compact_int (hw.mul (continuous_finsetProd _ fun x _ => high_cont g β 0 x))
  have hh (U : Rect.Configuration g l) :
      E.indicator (fun _ => (1:ℝ)) U ≤ (∏ x ∈ S, high β 0 x U) * c := by
    unfold high c
    rw [← Real.exp_sum,← Real.exp_add]
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU,Real.one_le_exp_iff]
      simp only [sub_zero,← Finset.mul_sum,neg_mul,← sub_eq_add_neg,← mul_sub]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hs U hU))
    rw [Set.indicator_of_notMem hU]
    exact (Real.exp_pos _).le
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hp : 0 ≤ price μ β l :=
    div_nonneg (neg_nonneg.mpr (Orbit.log_nonpos μ l hb)) (Nat.cast_nonneg _)
  rw [Orbit.expect,div_le_iff₀ (Rect.positive μ β l),mul_comm (Real.exp _ ^ m)]
  calc
    _ ≤ ∫ U, (W U * ∏ x ∈ S, high β 0 x U) * c ∂(Rect.prior g l μ) := by
      refine integral_mono ?_ (hi.mul_const c) ?_
      · change Integrable (fun U => W U * E.indicator (fun _ => (1:ℝ)) U) _
        simp_rw [← Set.indicator_mul_right E W (fun _ => (1:ℝ)), mul_one]
        exact (Slice.compact_int hw).indicator he.measurableSet
      intro U
      change W U * _ ≤ W U * _ * c
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hh U) (Real.exp_pos _).le
    _ ≤ (Rect.normalizer μ l β * Real.exp (price μ β l - β / 16 * 0)^S.card) * c := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (moment μ β 0 hl S) hc
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Rect.positive μ β l).le
      unfold c
      rw [mul_zero,sub_zero,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul,
        Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : (S.card:ℝ) ≤ m) hp]

theorem site_tail {β : ℝ} (hb : 0 ≤ β) (hl : ∀ a, Even (l a).val)
    (δ : ℝ) (S : Finset (Rect.Site l)) :
    Orbit.expect μ β ((siteEvent δ S).indicator (fun _ => (1:ℝ))) ≤
      Real.exp (price μ β l - β / 16 * δ)^S.card := by
  refine tail μ hb hl S S.card le_rfl δ (siteEvent_closed g δ S) ?_
  intro U hU
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨d,hd⟩ := hU x hx
  exact hd.trans (face_le x d U)

theorem face_tail {β : ℝ} (hb : 0 ≤ β) (hl : ∀ a, Even (l a).val)
    (δ : ℝ) (S : Finset (Seam.Face l)) :
    Orbit.expect μ β ((faceEvent δ S).indicator (fun _ => (1:ℝ))) ≤
      Real.exp (price μ β l - β / 16 * δ)^S.card := by
  refine tail μ hb hl (S.image Prod.fst) S.card card_image_le δ (faceEvent_closed g δ S) ?_
  intro U hU
  have hsub : S ⊆ (S.image Prod.fst) ×ˢ (univ : Finset Directions) :=
    fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp,mem_univ _⟩
  calc
    _ = ∑ _ ∈ S, δ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, Seam.observable p U := sum_le_sum fun p hp => hU p hp
    _ ≤ ∑ p ∈ (S.image Prod.fst) ×ˢ (univ : Finset Directions), Seam.observable p U :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Mirror.face_nonneg p U)
    _ ≤ _ := by
      rw [sum_product]
      exact sum_le_sum fun x _ => anchor x U

theorem site_tail_small {q δ : ℝ} (hq : 0 < q) (hd : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ (l : Rect.Size), (∀ a, Even (l a).val) →
      ∀ S : Finset (Rect.Site l),
        Orbit.expect μ β ((siteEvent δ S).indicator (fun _ => (1:ℝ))) ≤ q^S.card := by
  filter_upwards [eventually_ge_atTop (0:ℝ),cheap μ hq hd] with β hb h l hl S
  exact (site_tail μ hb hl δ S).trans (pow_le_pow_left₀ (Real.exp_pos _).le (h l) _)

theorem face_tail_small {q δ : ℝ} (hq : 0 < q) (hd : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ (l : Rect.Size), (∀ a, Even (l a).val) →
      ∀ S : Finset (Seam.Face l),
        Orbit.expect μ β ((faceEvent δ S).indicator (fun _ => (1:ℝ))) ≤ q^S.card := by
  filter_upwards [eventually_ge_atTop (0:ℝ),cheap μ hq hd] with β hb h l hl S
  exact (face_tail μ hb hl δ S).trans (pow_le_pow_left₀ (Real.exp_pos _).le (h l) _)

end Chess
