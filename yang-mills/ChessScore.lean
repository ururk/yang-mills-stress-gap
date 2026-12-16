import ChessMoment
import ChessPatch
import ChessEmbedDisjoint
import ChessContour
import BondHaar

/-! A separating swap forces a contour of detectable differences.
A mixed plaquette with small action is rare before the swap. Otherwise
the first replica has a high-action face after the swap. -/
noncomputable section
namespace Chess
open MeasureTheory Slice
open YangMills (Axis GaugeGroup)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

abbrev Label := (Bool × Bool) × (Bool × Bool) × Option Mark

def probe (β k : ℝ) (a : Axis) (ha : 0 < a) (b : Option Mark) (x : Rect.Site l)
    (z : Bond.Twins g l) :=
  match b with
  | none => high β (1/k) x z.1
  | some u => mixed k a ha x (patch a u x) z

theorem probe_cont (g : GaugeGroup) (β k : ℝ) (a : Axis) (ha : 0 < a)
    (b : Option Mark) (x : Rect.Site l) :
    Continuous (probe (g:=g) β k a ha b x) := by
  cases b with
  | none => exact (high_cont g β (1/k) x).comp continuous_fst
  | some u => exact mixed_cont k a ha x (patch a u x)

theorem detectable {β k : ℝ} (hb : 0 ≤ β) (hk : 0 < k) (hl : ∀ a, 2 ≤ (l a).val)
    (a : Axis) (ha : 0 < a) (x : Rect.Site l) (P : Rect.Edge l → Prop)
    (ho : P (x,0) ↔ ¬P (x + Pi.single a 1,0)) (z : Bond.Twins g l) :
    ∃ b, 1 ≤ probe β k a ha b x z ∨ 1 ≤ probe β k a ha b x (Bond.flipAt P z) := by
  rcases le_total (1/k) (Seam.observable (x,dir a ha) (Bond.flipAt P z).1) with h | h
  · exact ⟨none,Or.inr (high_face hb _ _ _ h)⟩
  obtain ⟨b,he⟩ := patch_matches (g:=g) hl a ha x P ho
  refine ⟨some b,Or.inl ?_⟩
  rw [probe,mixed,he,Real.one_le_exp_iff,sub_nonneg,mul_comm]
  exact (le_div_iff₀ hk).mp h

theorem rare (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hg : g.IsSimple) {q : ℝ} (hq : 0 < q) :
    ∃ k : ℝ, 0 < k ∧ (∫ v, Real.exp (1 - k * Mirror.w v) ∂μ) ≤ q := by
  obtain ⟨k,hk,he⟩ := Bond.small_haar μ hg (div_pos hq (Real.exp_pos 1))
  refine ⟨k,hk,?_⟩
  simp_rw [sub_eq_add_neg,← neg_mul,Real.exp_add,integral_const_mul]
  rw [mul_comm]
  exact ((lt_div_iff₀ (Real.exp_pos 1)).mp he).le

variable (h : ℕ+) (i : Fin 4) (β k : ℝ)

def score (j : Label) (p : Grid (2*h.val)) (z : Bond.Twins g (shape h i)) :=
  if color p = j.2.1 then probe β k (axis j.1) (axis_pos j.1) j.2.2 (place h i j.1 p) z
  else 0

theorem score_cont (g : GaugeGroup) (j : Label) (p : Grid (2*h.val)) :
    Continuous (score (g:=g) h i β k j p) := by
  unfold score
  split
  · exact probe_cont _ _ _ _ _ _ _
  · exact continuous_const

theorem score_nonneg (j : Label) (p : Grid (2*h.val)) (z : Bond.Twins g (shape h i)) :
    0 ≤ score h i β k j p z := by
  unfold score
  split
  · cases j.2.2 <;> exact (Real.exp_pos _).le
  · exact le_rfl

theorem cover (hb : 0 ≤ β) (hk : 0 < k) (R : Finset (Finset (Grid (2*h.val))))
    (hr : ∀ v : Grid (2*h.val+1) → Bool, (∀ j, v (j,0) = false) →
      (∀ j, v (j,Fin.last (2*h.val)) = true) → ∃ r ∈ R, ∀ p ∈ r, mixedCell v p)
    (P : Rect.Edge (shape h i) → Prop) (hc : Bond.Cut h P) (z : Bond.Twins g (shape h i)) :
    ∃ r ∈ R, ∀ p ∈ r, ∃ j, 1 ≤ score h i β k j p z ∨
      1 ≤ score h i β k j p (Bond.flipAt P z) := by
  obtain ⟨v,h₁,h₂,hv⟩ := embed h i P hc
  obtain ⟨r,hm,he⟩ := hr v h₁ h₂
  refine ⟨r,hm,fun p hp => ?_⟩
  obtain ⟨d,ho⟩ := hv p (he p hp)
  obtain ⟨b,hb'⟩ := detectable hb hk (Bond.sides h i) (axis d) (axis_pos d) _ P ho z
  exact ⟨(d,color p,b),by simpa only [score,if_true] using hb'⟩

end Chess
