import CutBinomial
import CutHankel

/-! Iterate reflection differences on the same Wilson torus. Every application
shortens the available half window by two physical units. -/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson MeasureTheory Filter

variable {g : GaugeGroup} {l : ℕ+} {μ : Measure g.image} {β : ℝ}
    {A : ℕ → ℝ} {H : ℕ}

theorem States.tower_exists [IsProbabilityMeasure μ] (s : States l μ β A H) (r : ℕ) :
    Nonempty (States l μ β (tower A r) (H-2*r)) := by
  induction r with
  | zero => simpa [tower] using (show Nonempty (States l μ β A H) from ⟨s⟩)
  | succ r ih =>
    rw [tower_succ, show H-2*(r+1) = H-2*r-2 by omega]
    exact ⟨ih.some.difference⟩

theorem tower_symm (hs : ∀ a, 1 ≤ a → a < H → A (2*a) = A (2*(H-a))) (r : ℕ) :
    ∀ a, 1 ≤ a → a < H-2*r →
      tower A r (2*a) = tower A r (2*(H-2*r-a)) := by
  induction r with
  | zero => simpa [tower] using hs
  | succ r ih =>
    intro a ha haH
    rw [tower_succ]
    simp only [delta]
    rw [show 2*a+2 = 2*(a+1) by omega, show 2*a+4 = 2*(a+2) by omega,
      ih a ha (by omega), ih (a+1) (by omega) (by omega), ih (a+2) (by omega) (by omega),
      show 2*(H-2*r-a) = 2*(H-2*(r+1)-a)+4 by omega,
      show 2*(H-2*r-(a+1)) = 2*(H-2*(r+1)-a)+2 by omega,
      show 2*(H-2*r-(a+2)) = 2*(H-2*(r+1)-a) by omega]
    ring

theorem States.binomial [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (s : States l μ β A H) (hl : Even l.val)
    (hs : ∀ a, 1 ≤ a → a < H → A (2*a) = A (2*(H-a)))
    (r n : ℕ) (hn : 1 ≤ n) (h : 2*(n+2)+2*r ≤ H) :
    0 ≤ tower A r (2*n) ∧
      (Nat.choose (n-1+2*r) (2*r) : ℝ) * tower A r (2*n) ≤ A 2 := by
  refine ⟨(s.tower_exists r).some.diagonal hl n hn (by omega),binomial_window A r n hn ?_ ?_⟩
  · intro j hj a ha han
    exact (s.tower_exists j).some.diagonal hl a ha (by omega)
  intro j hj a ha han
  exact half_window _ (tower_symm hs j) ((s.tower_exists j).some.midpoint hl) ha (by omega)

variable {B : Maxwell.Reference g} {C : WilsonFamily g}

/-- A single mesh threshold suffices for every order and admissible window. -/
theorem uniform_orders (L : WilsonData B C) {v : C.Token} (hv : WilsonPair.Reflected C v) :
    ∀ᶠ N : ℕ in atTop, ∀ p H : ℕ, (C.period p).val = 2*H →
      ∀ r n : ℕ, 1 ≤ n → 2*(n+2)+2*r ≤ H →
        let A := corr C v N p
        0 ≤ tower A r (2*n) ∧
          (Nat.choose (n-1+2*r) (2*r) : ℝ) * tower A r (2*n) ≤ A 2 := by
  let := C.probability
  let := C.invariantHaar
  filter_upwards [hv,local_time L.regular v] with N hr hu
  intro p H h r n hn hH
  have hl : Even (C.period p * C.denominator N).val := by
    change Even ((C.period p).val * (C.denominator N).val)
    rw [h]
    exact (even_two.mul_right H).mul_right _
  refine (rawStates L hr hu p h).binomial hl ?_ r n hn hH
  intro a ha haH
  rw [corr_symm L hr p h (2*a) (by omega), Nat.mul_sub]

/-- Exponential suppression when the order also grows. This leaves open the
fixed-order large-distance estimate required for the mass gap. -/
theorem growing_order (L : WilsonData B C) {v : C.Token} (hv : WilsonPair.Reflected C v) :
    ∀ᶠ N : ℕ in atTop, ∀ p H : ℕ, (C.period p).val = 2*H →
      ∀ r : ℕ, 2 ≤ r → 6*r+6 ≤ H →
        let A := corr C v N p
        (4:ℝ)^(2*r) * tower A r (2*(2*r+1)) ≤ (2*r:ℝ) * A 2 := by
  filter_upwards [uniform_orders L hv] with N hN
  intro p H h r hr hH
  obtain ⟨hp,hb⟩ := hN p H h r (2*r+1) (by omega) (by omega)
  have hchoose := (Nat.four_pow_lt_mul_centralBinom (2*r) (by omega)).le
  rw [Nat.centralBinom, show 2*(2*r) = 2*r+1-1+2*r by omega] at hchoose
  have he : (4:ℝ)^(2*r) ≤ (2*r:ℝ) * Nat.choose (2*r+1-1+2*r) (2*r) := by
    exact_mod_cast hchoose
  refine (mul_le_mul_of_nonneg_right he hp).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end WilsonCut
