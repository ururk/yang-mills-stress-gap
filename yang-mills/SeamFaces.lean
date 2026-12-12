import SeamPhysical
import SeamAverage
import SeamCount
import SeamWilson

/-! Express the two-strip interaction as a weighted sum of actual
plaquette covariances on the corresponding periodic Wilson lattice. -/
noncomputable section
namespace Seam
open YangMills (GaugeGroup timeAxis)
open MeasureTheory Pressure
open scoped WilsonCut Matrix.Norms.Frobenius

variable {g : GaugeGroup} {l : Rect.Size}

def observable (p : Face l) (U : Rect.Configuration g l) := Rect.face U p

theorem observable_cont (g : GaugeGroup) (p : Face l) :
    Continuous (observable (g:=g) p) := by
  have hp : Continuous (fun U : Rect.Configuration g l =>
      Rect.plaquette U p.1 p.2.val.1 p.2.val.2) := by
    unfold Rect.plaquette
    fun_prop
  have ht := hp.subtype_val.subtype_val.matrix_trace
  exact continuous_const.sub ((Complex.continuous_re.comp ht).div_const _)

variable (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ)

def pair (h : ℕ) [NeZero h] (s t : ℝ) (p q : Face l) :=
  cov (Rect.prior g l μ) (base β) (bill β (firstCut h)) (bill β (secondCut h))
    s t (observable p) (observable q)

theorem expand (l : Rect.Size) (h : ℕ) [NeZero h] (s t : ℝ) :
    connected μ β l h s t =
      β^2 * ∑ p : Face l, ∑ q : Face l, share 1 (firstCut h) p * share 1 (secondCut h) q *
        pair μ β h s t p q := by
  apply average _ (base_cont g l β) (bill_cont _ _ _ _) (bill_cont _ _ _ _)
    s t observable (observable_cont g) (share 1 (firstCut h)) (share 1 (secondCut h)) β
  · intro U
    exact congrArg (β * ·) (Rect.translated 1 (firstCut h) U)
  intro U
  exact congrArg (β * ·) (Rect.translated 1 (secondCut h) U)

def mass (l : Rect.Size) (h : ℕ) := 6 * (Fintype.card (Rect.Site l) : ℝ) / (2*h:ℕ)

theorem length {h : ℕ} [NeZero h] (i : Fin 4) :
    (box h i timeAxis).val = 2*(2*h)*1 := by
  have hh := NeZero.ne h
  have ht : cube 2 ≤ step (2*h) i :=
    le_trans (fun _ => show 2 ≤ 2*h by omega) (step_ge _ _)
  unfold box
  rw [Rect.length_eq _ ht,step_current]
  rfl

/-- An upper bound on individual signed connected correlations.
Only the plaquettes with positive weight in the appropriate strips matter. -/
def Small (h : ℕ) [NeZero h] : Prop :=
  ∀ (i : Fin 4), ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) 1,
    ∀ p q : Face (box h i), 0 < share 1 (firstCut h) p →
      0 < share 1 (secondCut h) q →
      (β * mass (box h i) h)^2 * pair μ β h s t p q ≤ 1/30000

theorem small_covariance {h : ℕ} [NeZero h] (hs : Small μ β h)
    (i : Fin 4) {s t : ℝ} (hu : s ∈ Set.Ioo (0:ℝ) 1) (hv : t ∈ Set.Ioo (0:ℝ) 1) :
    connected μ β (box h i) h s t ≤ 1/30000 := by
  have hh := NeZero.ne h
  let l := box h i
  let M := mass l h
  have hcard : 0 < Fintype.card (Rect.Site l) := Fintype.card_pos
  have hM : 0 < M := by unfold M mass; positivity
  have h₁ := total 1 (by decide) (length (h:=h) i) (by omega : 2 ≤ 2*h) (firstCut h)
  have h₂ := total 1 (by decide) (length (h:=h) i) (by omega : 2 ≤ 2*h) (secondCut h)
  have hp := pair_bound (share_nonneg 1 (l:=l) (firstCut h))
    (share_nonneg 1 (l:=l) (secondCut h)) (F := pair μ β h s t) (D := 1/30000 / (β*M)^2)
  by_cases hz : β = 0
  · rw [expand,hz]
    norm_num
  have hn : 0 < (β*M)^2 := sq_pos_of_ne_zero (mul_ne_zero hz hM.ne')
  have hb := hp fun p q ha hb => (le_div_iff₀ hn).mpr
    (by rw [mul_comm]; exact hs i s hu t hv p q ha hb)
  rw [h₁,h₂] at hb
  change _ ≤ M * M * _ at hb
  rw [expand]
  apply le_trans (mul_le_mul_of_nonneg_left hb (sq_nonneg β))
  rw [← mul_assoc,← sq, ← mul_pow,mul_div_cancel₀ _ hn.ne']

variable [μ.IsHaarMeasure]

theorem small_loss {h : ℕ} [NeZero h] (hs : Small μ β h) (i : Fin 4) :
    loss μ β h i ≤ 1/30000 := by
  obtain ⟨s,hu,t,hv,he⟩ := physical μ β (h:=h) (length i)
  exact he.le.trans (small_covariance μ β hs i hu hv)

theorem small_test {h : ℕ} [NeZero h] (hs : Small μ β h) :
    Physical.drop μ β (2*h) ≤ 1/1000 :=
  (pressure μ β (Nat.pos_of_ne_zero (NeZero.ne h)) (small_loss μ β hs)).trans (by norm_num)

end Seam
