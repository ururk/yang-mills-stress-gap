import SliceMean
import SliceLocalTarget

/-! A test using the weighted mean square of mixed free energy
differences. Large exceptional values are allowed. -/
noncomputable section
namespace Slice
open scoped WilsonCut
open YangMills YangMills.Wilson MeasureTheory Filter Physical

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ) (h : ℕ+)

def MeanTest : Prop :=
  ∀ i : Fin 4, ∃ e f : Listing h i,
    total μ (joint (amplitude μ β h i)) (path e) (path f) ≤ 1/30000

variable [μ.IsHaarMeasure]

theorem weight_eq (i : Fin 4) (a b : Finset (Edges h i)) (z u : Values g h i) :
    let f := pin μ (joint (amplitude μ β h i)) a b
    weight f z u = (f z * f u + f (z.1,u.2) * f (u.1,z.2)) *
      (difference μ β h i a b z u)^2 := by
  let f := pin μ (joint (amplitude μ β h i)) a b
  have hp (v) : 0 < f v := pin_pos μ (joint_cont (state μ β h i))
    (joint_pos (state μ β h i)) a b v
  have he : Real.log (f z * f u / (f (z.1,u.2) * f (u.1,z.2))) =
      difference μ β h i a b z u := by
    rw [Real.log_div (mul_pos (hp _) (hp _)).ne' (mul_pos (hp _) (hp _)).ne',
      Real.log_mul (hp _).ne' (hp _).ne', Real.log_mul (hp _).ne' (hp _).ne', ← sub_sub]
    rfl
  exact congrArg (fun x : ℝ => (f z * f u + f (z.1,u.2) * f (u.1,z.2)) * x^2) he

theorem mean_info (i : Fin 4) (A B : Reveal (boundary h i)) :
    information μ β h i ≤ total μ (joint (amplitude μ β h i)) A B := by
  apply mean_bound μ (state μ β h i) A B
  intro x x' y y' hx hy
  exact wave_local μ β h (fun e he => hx e ((mem_boundary h i e).mpr he))
    (fun e he => hy e ((mem_boundary h i e).mpr he))

theorem mean_test (hm : MeanTest μ β h) : Physical.drop μ β (2*h.val) ≤ 1/1000 := by
  apply info_test μ β h
  intro i
  obtain ⟨e,f,he⟩ := hm i
  exact (mean_info μ β h i (path e) (path f)).trans he

theorem target_of_mean
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧
        ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
          ∃ d : ℕ+, ((2*d.val:ℕ):ℝ) ≤ K * (run.family.denominator N).val ∧
            @MeanTest _ run.family.haar run.family.probability (run.family.beta N p) d) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_window
  intro G hG
  obtain ⟨B,run,hr,K,hK,h⟩ := input G hG
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  refine ⟨B,run,hr,K,hK,direct (h.mono fun p hp => hp.mono ?_)⟩
  rintro N ⟨m,hm,hb⟩
  exact ⟨2*m.val,Nat.le_mul_of_pos_right _ m.property,hm,mean_test _ _ _ hb⟩

end Slice
