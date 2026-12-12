import CutHankel

/-! Compare the two reflected differences on the same finite lattice.
All fields are kept at positive physical separation. -/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson MeasureTheory Filter

variable {g : GaugeGroup} {l : ℕ+} {μ : Measure g.image} {β : ℝ}
    {A : ℕ → ℝ} {H : ℕ}

namespace States
variable [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

/-- Fourth differences are positive, and the far end of the finite
cylinder does not reverse their upper comparison on this window. -/
theorem loss (s : States l μ β A H) (hl : Even l.val)
    (hd : ∀ a, 1 ≤ a → a < H-2 → delta A (2*a) = delta A (2*((H-2)-a)))
    {n : ℕ} (hn : 1 ≤ n) (hnH : 2*(n+3) ≤ H) :
    0 ≤ delta (delta A) (2*n) ∧
      delta (delta A) (2*n) ≤ delta A (2*n) - delta A (2*(n+1)) := by
  refine ⟨s.difference.difference.diagonal hl _ hn (by omega),?_⟩
  have h := half_window (delta A) hd (s.difference.midpoint hl) (n := n+1)
    (by omega) (by omega)
  change (delta A (2*n) - delta A (2*n+2)) -
    (delta A (2*n+2) - delta A (2*n+4)) ≤ _
  rw [show 2*(n+1) = 2*n+2 by omega]
  apply sub_le_self
  exact sub_nonneg.mpr (by convert h using 2 <;> omega)

/-- A single late contraction on one torus controls every earlier
even separation up to that point, including cases with a vanishing norm. -/
theorem backward (s : States l μ β A H) (hl : Even l.val)
    {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (hn : 1 ≤ n) (hnH : n+1 < H)
    (h : A (2*(n+1)) ≤ q * A (2*n)) :
    A (2*n) ≤ q^(n-1) * A 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hc := s.hankel hl n (n+2) hn (by omega) (by omega) (by omega)
    rw [show n+(n+2) = 2*(n+1) by omega] at hc
    have hn0 := s.diagonal hl n hn (by omega)
    have hr : A (2*(n+1)) ≤ q * A (2*n) := by
      by_cases hp : 0 < A (2*(n+1))
      · apply le_of_mul_le_mul_right _ hp
        rw [← sq, mul_assoc, mul_comm q]
        exact hc.trans (by
          rw [mul_assoc,mul_comm _ q]
          exact mul_le_mul_of_nonneg_left h hn0)
      exact (le_of_not_gt hp).trans (mul_nonneg hq hn0)
    refine hr.trans ((mul_le_mul_of_nonneg_left (ih (by omega) hr) hq).trans_eq ?_)
    rw [← mul_assoc,← pow_succ', show n-1+1 = n.succ-1 by omega]

end States

variable {B : Maxwell.Reference g} {C : WilsonFamily g}

/-- No continuum data enter the estimate. A uniform positive fractional
loss at one physical separation implies an exponential bound there. -/
theorem finite_contraction (L : WilsonData B C) {v : C.Token} (hv : WilsonPair.Reflected C v) :
    ∀ᶠ N : ℕ in atTop, ∀ p H : ℕ, (C.period p).val = 2*H →
      ∀ n : ℕ, 1 ≤ n → 2*(n+3) ≤ H →
        let A := corr C v N p
        0 ≤ delta (delta A) (2*n) ∧
        delta (delta A) (2*n) ≤ delta A (2*n) - delta A (2*(n+1)) ∧
        ∀ q : ℝ, 0 ≤ q → (1-q)*delta A (2*n) ≤ delta (delta A) (2*n) →
          delta A (2*n) ≤ q^(n-1) * A 2 := by
  let := C.probability
  let := C.invariantHaar
  filter_upwards [hv,local_time L.regular v] with N hr hu
  intro p H h n hn hH
  have hl : Even (C.period p * C.denominator N).val := by
    change Even ((C.period p).val * (C.denominator N).val)
    rw [h]
    exact (even_two.mul_right H).mul_right _
  let s := rawStates L hr hu p h
  have hd := delta_symm L hr p h
  obtain ⟨h0,h1⟩ := s.loss hl hd hn hH
  refine ⟨h0,h1,fun q hq hL => ?_⟩
  have hR : delta (corr C v N p) (2*(n+1)) ≤ q * delta (corr C v N p) (2*n) := by
    linarith only [h1,hL]
  refine (s.difference.backward hl hq hn (by omega) hR).trans
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq _))
  have hs (a : ℕ) (_ : 1 ≤ a) (ha : a < H) :
      corr C v N p (2*a) = corr C v N p (2*(H-a)) := by
    rw [corr_symm L hr p h (2*a) (by omega), Nat.mul_sub]
  simpa using (s.centered_bound hl hs hd (n := 1) le_rfl (by omega)).2

end WilsonCut
