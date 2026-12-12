import CutForm
import CutPair

/-! Reflection states for the physical time samples on the finite torus.
The fields need not be real valued. The OS reflection supplies conjugation. -/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson MeasureTheory Filter

variable {g : GaugeGroup} {l : ℕ+} {μ : Measure g.image} {β : ℝ}
    {A : ℕ → ℝ} {H : ℕ}

/-- A finite portion of the Hankel matrix comes from the Wilson reflection
form. The moving time index labels the whole inserted block. -/
structure States (l : ℕ+) (μ : Measure g.image) (β : ℝ) (A : ℕ → ℝ) (H : ℕ) where
  field : ℕ → Configuration g l → ℂ
  cont (n : ℕ) : Continuous (field n)
  half (n : ℕ) : 1 ≤ n → n < H → Half (field n)
  cross (a b : ℕ) : form μ β (field a) (field b) = A (a+b)

lemma Half.sub {F G : Configuration g l → ℂ} (h : Half F) (k : Half G) : Half (F-G) := by
  intro U V hh
  simp only [Pi.sub_apply,h U V hh,k U V hh]

namespace States
variable [IsProbabilityMeasure μ]

def difference (s : States l μ β A H) : States l μ β (delta A) (H-2) where
  field n := s.field n - s.field (n+2)
  cont n := (s.cont n).sub (s.cont _)
  half n hn hN := (s.half n hn (by omega)).sub (s.half (n+2) (by omega) (by omega))
  cross a b := by
    rw [sub_form μ β (s.cont _) (s.cont _) (s.cont _) (s.cont _)]
    simp only [s.cross, delta, show a+(b+2) = a+b+2 by omega,
      show a+2+b = a+b+2 by omega, show a+2+(b+2) = a+b+4 by omega]

variable [μ.IsHaarMeasure]

theorem diagonal (s : States l μ β A H) (hl : Even l.val)
    (a : ℕ) (ha : 1 ≤ a) (haH : a < H) : 0 ≤ A (2*a) := by
  rw [two_mul, ← s.cross]
  exact reflection_positive μ hl β (s.cont a) (s.half a ha haH)

theorem midpoint (s : States l μ β A H) (hl : Even l.val)
    (a b : ℕ) (ha : 1 ≤ a) (haH : a < H) (hb : 1 ≤ b) (hbH : b < H) :
    0 ≤ A (2*a) + A (2*b) - 2 * A (a+b) := by
  have h : 0 ≤ form μ β (s.field a - s.field b) (s.field a - s.field b) :=
    reflection_positive μ hl β ((s.cont a).sub (s.cont b))
      ((s.half a ha haH).sub (s.half b hb hbH))
  rw [sub_form μ β (s.cont a) (s.cont b) (s.cont a) (s.cont b), s.cross,s.cross,
    s.cross,s.cross,add_comm b a] at h
  rw [two_mul a,two_mul b]
  linarith only [h]

theorem hankel (s : States l μ β A H) (hl : Even l.val)
    (a b : ℕ) (ha : 1 ≤ a) (haH : a < H) (hb : 1 ≤ b) (hbH : b < H) :
    A (a+b) ^ 2 ≤ A (2*a) * A (2*b) := by
  rw [two_mul a,two_mul b,← s.cross,← s.cross,← s.cross]
  exact form_cs μ hl β (s.cont a) (s.cont b) (s.half a ha haH) (s.half b hb hbH)

theorem centered_bound (s : States l μ β A H) (hl : Even l.val)
    (hs : ∀ a, 1 ≤ a → a < H → A (2*a) = A (2*(H-a)))
    (hd : ∀ a, 1 ≤ a → a < H-2 → delta A (2*a) = delta A (2*((H-2)-a)))
    {n : ℕ} (hn : 1 ≤ n) (hnH : 2*(n+2) ≤ H) :
    0 ≤ delta A (2*n) ∧ (n : ℝ) * (n+1) / 2 * delta A (2*n) ≤ A 2 := by
  exact ⟨s.difference.diagonal hl n hn (by omega),
    finite_even_bound A (s.diagonal hl) hs (s.midpoint hl)
      (fun _ ha h => half_window (delta A) hd (s.difference.midpoint hl) ha h) hn hnH⟩

end States

variable {B : Maxwell.Reference g} {C : WilsonFamily g}

def rawStates (L : WilsonData B C) {v : C.Token} {N : ℕ}
    (hv : ∀ p x U, C.insertion N p v (timeMirror x) U =
      star (C.insertion N p v x (timeMirrorLinks U)))
    (hN : ∀ (p n : ℕ), 1 ≤ n → 2*n < (C.period p).val →
      Half (C.insertion N p v (tick C N p n)))
    (p : ℕ) {H : ℕ} (h : (C.period p).val = 2*H) :
    States (C.period p * C.denominator N) C.haar (C.beta N p) (corr C v N p) H where
  field n := C.insertion N p v (tick C N p n)
  cont _ := L.regular.continuous _ _ _ _
  half n hn hH := hN p n hn (by omega)
  cross a b := congrArg Complex.re (pair_cross L hv p a b)

/-- This estimate holds before the continuum limits. The mesh threshold
does not depend on the period or the physical separation. -/
theorem torus_bound (L : WilsonData B C) {v : C.Token} (hv : WilsonPair.Reflected C v) :
    ∀ᶠ N : ℕ in atTop, ∀ p H : ℕ, (C.period p).val = 2*H →
      ∀ n : ℕ, 1 ≤ n → 2*(n+2) ≤ H →
        0 ≤ delta (corr C v N p) (2*n) ∧
        (n:ℝ) * (n+1) / 2 * delta (corr C v N p) (2*n) ≤ corr C v N p 2 := by
  let := C.probability
  let := C.invariantHaar
  filter_upwards [hv,local_time L.regular v] with N hr hu
  intro p H h n hn hH
  have hl : Even (C.period p * C.denominator N).val := by
    change Even ((C.period p).val * (C.denominator N).val)
    rw [h]
    exact (even_two.mul_right H).mul_right _
  refine (rawStates L hr hu p h).centered_bound hl ?_ (delta_symm L hr p h) hn hH
  intro a ha haH
  rw [corr_symm L hr p h (2*a) (by omega), Nat.mul_sub]

end WilsonCut
