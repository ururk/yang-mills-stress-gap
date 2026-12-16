import FrostLocal
import FrostAnimals

/-! Restrict to configurations with no large connected cluster of
high-cost plaquettes. Charge the omitted Wilson weight to an initial
connected set of exactly the threshold size. -/
noncomputable section
namespace Frost
open MeasureTheory Finset
open YangMills (GaugeGroup timeAxis)
open scoped Classical WilsonCut

variable {g : GaugeGroup}

def clean (M β : ℝ) (n : ℕ) (l : Rect.Size) : Set (Rect.Configuration g l) :=
  {U | ∀ s : Finset (Seam.Face l), Frost.Cluster s → n ≤ s.card →
    ¬ (∀ p ∈ s, M/β ≤ Seam.observable p U)}

def cleanZ (μ : Measure g.image) (M β : ℝ) (n : ℕ) (l : Rect.Size) :=
  ∫ U in clean M β n l, Real.exp (-β * Rect.wilsonEnergy U) ∂(Rect.prior g l μ)

theorem clean_open (g : GaugeGroup) (M β : ℝ) (n : ℕ) (l : Rect.Size) :
    IsOpen (clean (g:=g) M β n l) := by
  have he : clean (g:=g) M β n l = ⋂ s : Finset (Seam.Face l), ⋂ _ : Frost.Cluster s,
      ⋂ _ : n ≤ s.card, (Chess.faceEvent (g:=g) (M/β) s)ᶜ := by
    ext U
    simp only [clean,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_compl_iff,Chess.faceEvent]
  rw [he]
  exact isOpen_iInter_of_finite fun s => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => (Chess.faceEvent_closed g _ s).isOpen_compl

variable (μ : Measure g.image) [IsProbabilityMeasure μ]

private theorem cover_loss (M β : ℝ) (n : ℕ) (l : Rect.Size)
    (R : Finset (Finset (Seam.Face l)))
    (hR : ∀ s, Frost.Cluster s → n ≤ s.card → ∃ t ∈ R, t ⊆ s)
    (q : ℝ) (hq : ∀ t ∈ R, Orbit.expect μ β ((Chess.faceEvent (M/β) t).indicator
      (fun _ => (1:ℝ))) ≤ q) :
    0 ≤ Rect.normalizer μ l β - cleanZ μ M β n l ∧
    Rect.normalizer μ l β - cleanZ μ M β n l ≤ R.card * q * Rect.normalizer μ l β := by
  let ν := Rect.prior g l μ
  let W (U : Rect.Configuration g l) := Real.exp (-β * Rect.wilsonEnergy U)
  let F (t : Finset (Seam.Face l)) := (Chess.faceEvent (M/β) t).indicator W
  have hi : Integrable W ν := Slice.compact_int (Seam.base_cont g l β)
  have hn (t) (U) : 0 ≤ F t U :=
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) U
  have ht (t) (_ : t ∈ R) : Integrable (F t) ν :=
    hi.indicator (Chess.faceEvent_closed g _ t).measurableSet
  have hu (t) (h : t ∈ R) : (∫ U, F t U ∂ν) ≤ q * Rect.normalizer μ l β := by
    have h' := (div_le_iff₀ (Rect.positive μ β l)).mp (hq t h)
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun U => ?_))) h'
    change (Chess.faceEvent (M/β) t).indicator W U =
      W U * (Chess.faceEvent (M/β) t).indicator (fun _ => (1:ℝ)) U
    by_cases hm : U ∈ Chess.faceEvent (M/β) t <;> simp [hm]
  have hm := (clean_open g M β n l).measurableSet
  have he : Rect.normalizer μ l β - cleanZ μ M β n l =
      ∫ U, ((clean M β n l)ᶜ).indicator W U ∂ν := by
    rw [integral_indicator hm.compl, setIntegral_compl hm hi]
    rfl
  rw [he]
  refine ⟨integral_nonneg (Set.indicator_nonneg fun _ _ => (Real.exp_pos _).le),?_⟩
  calc
    _ ≤ ∫ U, ∑ t ∈ R, F t U ∂ν := by
      refine integral_mono (hi.indicator hm.compl) (integrable_finsetSum _ ht) ?_
      intro U
      change ((clean M β n l)ᶜ).indicator W U ≤ ∑ t ∈ R, F t U
      by_cases hc : U ∈ (clean M β n l)ᶜ
      · have hx : ∃ t ∈ R, U ∈ Chess.faceEvent (M/β) t := by
          by_contra h
          apply hc
          intro s hs hn' hall
          obtain ⟨t,ht',hsub⟩ := hR s hs hn'
          exact h ⟨t,ht',fun p hp => hall p (hsub hp)⟩
        obtain ⟨t,ht',hx⟩ := hx
        rw [Set.indicator_of_mem hc]
        refine le_trans ?_ (single_le_sum (f:=fun j => F j U) (fun j _ => hn j U) ht')
        exact (Set.indicator_of_mem hx W).symm.le
      rw [Set.indicator_of_notMem hc]
      exact sum_nonneg fun j _ => hn j U
    _ ≤ ∑ _ ∈ R, q * Rect.normalizer μ l β := by
      rw [integral_finsetSum _ ht]
      exact sum_le_sum hu
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

private theorem cover_count {a : ℝ} (ha : 8 * (Real.log ((24:ℝ)^2) + 1) ≤ a)
    {m V n : ℕ} (hm : m ≤ V * (24^2)^n) :
    (m:ℝ) * Real.exp (-a/8)^n ≤ (V:ℝ) * Real.exp (-(n:ℝ)) := by
  have he : (24:ℝ)^2 * Real.exp (-a/8) ≤ Real.exp (-1) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
    linear_combination ha / 8
  have hm' : (m:ℝ) ≤ (V:ℝ) * ((24:ℝ)^2)^n := by exact_mod_cast hm
  refine (mul_le_mul_of_nonneg_right hm' (by positivity)).trans ?_
  rw [mul_assoc,← mul_pow]
  have hi : Real.exp (-(n:ℝ)) = Real.exp (-1)^n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hi]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (Nat.cast_nonneg _)

theorem clean_loss [μ.IsHaarMeasure] :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M ≥ M₀, ∀ β ≥ 1, ∀ l : Rect.Size,
      (∀ a, Even (l a).val) → Real.log β ≤ (l timeAxis).val → ∀ n : ℕ, 1 ≤ n →
      0 ≤ Rect.normalizer μ l β - cleanZ μ M β n l ∧
      Rect.normalizer μ l β - cleanZ μ M β n l ≤
        Fintype.card (Seam.Face l) * Real.exp (-(n:ℝ)) * Rect.normalizer μ l β := by
  obtain ⟨C,hC,h⟩ := scaled_tail μ
  have hlog := Real.log_nonneg (show 1 ≤ (24:ℝ)^2 by norm_num)
  refine ⟨C + 8 * (Real.log ((24:ℝ)^2) + 1),by positivity,?_⟩
  intro M hM β hb l hl ht n hn
  obtain ⟨R,hR,hr,hsub⟩ := animals l n hn
  have ha : 8 * (Real.log ((24:ℝ)^2) + 1) ≤ M-C := by linarith only [hM]
  have ht' (t) (hm : t ∈ R) :
      Orbit.expect μ β ((Chess.faceEvent (M/β) t).indicator (fun _ => (1:ℝ))) ≤
        Real.exp (-(M-C)/8)^n := by
    have hv := h β hb l hl ht (M-C) (by linarith only [hlog,ha]) t
    rwa [show C + (M-C) = M by ring,hr t hm] at hv
  obtain ⟨hnn,hu⟩ := cover_loss μ M β n l R hsub _ ht'
  exact ⟨hnn,hu.trans (mul_le_mul_of_nonneg_right (cover_count ha hR)
    (Rect.positive μ β l).le)⟩

end Frost
