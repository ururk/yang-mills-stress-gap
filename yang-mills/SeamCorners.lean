import SeamCovariance
import SeamLaw

/-! Each unit tilt removes a Wilson transfer factor. The four corners
therefore give the uncut chain, either single cut, and two opposite cuts. -/

noncomputable section
namespace Seam
open Thermal MeasureTheory
open scoped ComplexOrder

variable {X : Type} [TopologicalSpace X]

def weight (K : Kernel X) (H : ℕ) [NeZero H] (u : Fin H → X) :=
  ∏ i : Fin H, (K (u i, u (i+1))).re

def cost (K : Kernel X) {H : ℕ} [NeZero H] (i : Fin H) (u : Fin H → X) :=
  -Real.log (K (u i, u (i+1))).re

variable {K : Kernel X}

theorem weight_pos (hk : ∀ x y, 0 < K (x,y)) (H : ℕ) [NeZero H] (u : Fin H → X) :
    0 < weight K H u := Finset.prod_pos fun i _ =>
      (Complex.pos_iff.mp (hk (u i) (u (i+1)))).1

theorem weight_cont (K : Kernel X) (H : ℕ) [NeZero H] :
    Continuous (weight K H) :=
  continuous_finsetProd _ fun i _ =>
    Complex.continuous_re.comp (K.continuous.comp
      ((continuous_apply i).prodMk (continuous_apply (i+1))))

theorem cost_cont (hk : ∀ x y, 0 < K (x,y)) {H : ℕ} [NeZero H] (i : Fin H) :
    Continuous (cost K i) :=
  ((Complex.continuous_re.comp (K.continuous.comp
    ((continuous_apply i).prodMk (continuous_apply (i+1))))).log
      (fun u : Fin H → X => (Complex.pos_iff.mp (hk (u i) (u (i+1)))).1.ne')).neg

private theorem real_kernel (hk : ∀ x y, 0 < K (x,y)) (x y : X) :
    ((K (x,y)).re : ℂ) = K (x,y) :=
  (Complex.eq_re_of_ofReal_le (r := 0) (by simpa using (hk x y).le)).symm

private theorem exp_cost (hk : ∀ x y, 0 < K (x,y)) {H : ℕ} [NeZero H]
    (i : Fin H) (u : Fin H → X) : (Real.exp (cost K i u) : ℂ) = mark K i u := by
  rw [cost, Real.exp_neg, Real.exp_log (Complex.pos_iff.mp (hk _ _)).1,
    Complex.ofReal_inv, real_kernel hk]
  rfl

variable [MeasurableSpace X] (μ : Measure X)

private theorem tilt_num (hk : ∀ x y, 0 < K (x,y)) {H : ℕ} [NeZero H]
    (i j : Fin H) (s t : ℝ) (F : (Fin H → X) → ℂ)
    (he : ∀ u, (Real.exp (s * cost K i u + t * cost K j u) : ℂ) = F u) :
    tilt (Measure.pi (fun _ : Fin H => μ)) (weight K H) (cost K i) (cost K j) s t =
      num μ K H F := by
  unfold tilt num
  refine Eq.trans (Complex.ofReal_re _).symm ?_
  rw [← integral_complex_ofReal]
  apply congrArg Complex.re
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [weight, Complex.ofReal_mul, Complex.ofReal_prod, real_kernel hk, he]

variable [IsProbabilityMeasure μ] [TopologicalSpace.MetrizableSpace X]
  [CompactSpace X] [BorelSpace X]

theorem corners (hk : ∀ x y, 0 < K (x,y)) (h : ℕ) [NeZero h] :
    let T := tilt (Measure.pi (fun _ : Fin (2*h) => μ)) (weight K (2*h))
      (cost K (firstCut h)) (cost K (secondCut h))
    T 0 0 = partition μ K (2*h) ∧ T 1 0 = opened μ K (2*h) ∧
      T 0 1 = opened μ K (2*h) ∧ T 1 1 = twice μ K h := by
  have hn : ∀ z, K z ≠ 0 := fun z => (hk z.1 z.2).ne'
  have hi : num μ K (2*h) 1 = partition μ K (2*h) := by
    simpa [partition, emptyWord, List.ofFn_const] using
      num_cuts μ hn (∅ : Finset (Fin (2*h)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (tilt_num μ hk (firstCut h) (secondCut h) 0 0 1 (by simp)).trans hi
  · exact (tilt_num μ hk (firstCut h) (secondCut h) 1 0 (mark K (firstCut h))
      (by simp [exp_cost hk])).trans
      (num_mark μ hn (firstCut h))
  · exact (tilt_num μ hk (firstCut h) (secondCut h) 0 1 (mark K (secondCut h))
      (by simp [exp_cost hk])).trans
      (num_mark μ hn (secondCut h))
  · exact (tilt_num μ hk (firstCut h) (secondCut h) 1 1
      (mark K (firstCut h) * mark K (secondCut h))
      (by simp [Real.exp_add, exp_cost hk])).trans (num_pair μ hn h)

end Seam
