import ClusterTarget
import ClusterSign
import SignBarrier
import OrbitEquivalence

/-! The new test includes the original direct pressure test after
a fixed enlargement. It can apply even when the direct test fails. -/
noncomputable section
namespace Cluster
open MeasureTheory Filter YangMills YangMills.Wilson Pressure WilsonStrip

variable {g h : GaugeGroup} {s : ℕ} {B : Maxwell.Reference g} {C : WilsonFamily g}

private theorem enlarge (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) (d : ℕ+) (hs : 2 ≤ s) (ht : test (Rect.logZ μ β d) s ≤ 1/1000) :
    test (Rect.logZ μ β d) (32*s) ≤ 1/100000000000 := by
  rw [Physical.scale_test μ β d hs] at ht
  rw [Physical.scale_test μ β d (by omega : 2 ≤ 32*s), Nat.mul_assoc]
  exact Orbit.five μ β (hs.trans (Nat.le_mul_of_pos_right _ d.property)) ht

theorem direct (hs : 2 ≤ s) (h : Direct C s) : Test C 1 (32*s) := by
  let _ := C.probability
  let _ := C.invariantHaar
  apply of_arbitrary (by omega)
  refine h.mono fun p hp ε he => hp.mono fun N hn => one_at C N p _ _ he.le ?_
  apply (mul_le_mul_of_nonneg_left (enlarge C.haar (C.beta N p) (C.denominator N) hs hn)
    (factor_pos 1).le).trans
  norm_num [factor, coeff]

theorem sign {c r : ℝ} (S : Signs.Split g h c r) (ν : Measure h.image)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (W : WilsonData B C)
    (hr : 0 < r) (hslope : 4 < r * (2 * wilsonOneLoop B)) (hs : 2 ≤ s)
    (ht : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      test (Rect.logZ ν (c*C.beta N p) (C.denominator N)) s ≤ 1/1000) :
    Test C 8 (32*s) ∧ ∀ t : ℕ, 2 ≤ t → ¬ Direct C t := by
  refine ⟨of_arbitrary (by omega) ?_,fun _ h₂ => Signs.no_direct S ν W hr hslope h₂⟩
  refine ht.mono fun p hp ε hε => ?_
  refine (hp.and_eventually (sign_at S ν W hr hslope p (3 * ((C.period p).val / 2)) (32*s) (by omega) hε)).mono ?_
  rintro N ⟨hN,he⟩
  apply he
  apply (mul_le_mul_of_nonneg_left (enlarge ν (c*C.beta N p) (C.denominator N) hs hN)
    (factor_pos 8).le).trans
  norm_num [factor, coeff]

end Cluster
