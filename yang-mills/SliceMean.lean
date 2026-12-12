import SliceAverage
import SliceChain

/-! The upper bound is an expectation over two completions of the old
pins. Its weights use the uncrossed and crossed pairs of completions. -/
noncomputable section
namespace Slice
open MeasureTheory Finset Real

variable {I X : Type} [Fintype I] [MeasurableSpace X] (μ : Measure X)
    {S : Finset I}

def total (p : Pair I X → ℝ) (A B : Reveal S) :=
  ∑ i ∈ range A.count, ∑ j ∈ range B.count,
    ∫ z, average μ p (A.seen i) (B.seen j) (A.seen (i+1)) (B.seen (j+1)) z ∂law I μ

variable [DecidableEq I] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [BorelSpace X] [IsProbabilityMeasure μ]
    {p : Pair I X → ℝ}

theorem average_cell (hc : Continuous p) (hp : ∀ z, 0 < p z)
    {s t a b : Finset I} (hs : s ⊆ a) (ht : t ⊆ b) :
    (∫ z, p z * log (odds μ p s t a b z) ∂law I μ) ≤
      ∫ z, average μ p s t a b z ∂law I μ := by
  let f := pin μ p a b
  let r := odds μ p s t a b
  have hf : Continuous f := pin_cont μ hc a b
  have hr : Continuous r := odds_cont μ hc hp s t a b
  have hr' (z) : r z ≠ 0 := (odds_pos μ hc hp s t a b z).ne'
  have hm (z w) : r (mix a b z w) = r z := by
    unfold r odds
    rw [pin_mix μ p (le_refl a) (le_refl b), pin_mix μ p hs ht,
      pin_mix μ p (le_refl a) ht, pin_mix μ p hs (le_refl b)]
  have hlog : Continuous (fun z => log (r z)) := hr.log hr'
  have hi : Continuous (fun z => (r z)⁻¹) := hr.inv₀ hr'
  have hq : (∫ z, f z / r z ∂law I μ) = ∫ z, f z ∂law I μ := by
    unfold f
    simp only [div_eq_mul_inv]
    rw [← integrate_fixed μ a b hc hi (fun z w => congrArg Inv.inv (hm z w)),
      pin_integral μ hc a b]
    simpa only [r,div_eq_mul_inv] using inverse_norm μ hc hp hs ht
  have h1 : Integrable (fun z => f z * log (r z)) (law I μ) := compact_int (hf.mul hlog)
  have h2 : Integrable f (law I μ) := compact_int hf
  have h3 : Integrable (fun z => f z / r z) (law I μ) := compact_int (hf.div hr hr')
  calc
    _ = ∫ z, f z * log (r z) ∂law I μ :=
      integrate_fixed μ a b hc hlog (fun z w => congrArg log (hm z w))
    _ = ∫ z, f z * log (r z) - f z + f z / r z ∂law I μ := by
      rw [integral_add (h1.sub' h2) h3, integral_sub h1 h2, hq, sub_add_cancel]
    _ ≤ _ := integral_mono ((h1.sub' h2).add h3) (compact_int (average_cont μ hc hp s t a b))
      (average_bound μ hc hp hs ht)

theorem mean_bound {v : (I → X) → (I → X) → ℝ}
    (hv : State (Measure.pi (fun _ : I => μ)) v) (A B : Reveal S)
    (hloc : ∀ x x' y y', (∀ e ∈ S, x e = x' e) → (∀ e ∈ S, y e = y' e) →
      v x y = v x' y') :
    info (Measure.pi (fun _ : I => μ)) v ≤ total μ (joint v) A B := by
  rw [chain μ hv A B hloc]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    average_cell μ (joint_cont hv) (joint_pos hv) (A.step i) (B.step j)

end Slice
