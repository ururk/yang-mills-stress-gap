import BondSeparation
import BondTarget

/-! The connecting mass divided by the two-replica normalizer is a
probability. Bounding it requires no estimates uniform in boundary data. -/
noncomputable section
namespace Bond
open Slice MeasureTheory
open YangMills (GaugeGroup)
open scoped Classical WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) (h : ℕ+) (i : Fin 4)

def connection := error μ β (separated (l:=shape h i) β h)

omit [IsProbabilityMeasure μ] in
theorem probability (hb : 0 ≤ β) :
    connection μ β h i =
      (∫ z, ∑ s ∈ Finset.univ.filter (fun s => ¬ good (l:=shape h i) h s), term β s z
        ∂prior₂ g (shape h i) μ) / (Rect.normalizer μ (shape h i) β)^2 := by
  unfold connection error
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun z => ?_))
  dsimp only
  rw [abs_of_nonneg (sub_nonneg.mpr (separated_le hb h z)), sub_eq_iff_eq_add',
    ← term_sum β z]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (good h) (fun s => term β s z)).symm

theorem connection_le (hb : 0 ≤ β) : connection μ β h i ≤ estimate β h :=
  pointwise μ β (mass_estimate hb h i)

omit [IsProbabilityMeasure μ] in
theorem approx (he : connection μ β h i ≤ 1/60001) : Approx μ β h i := by
  let s := Finset.univ.filter (good (l:=shape h i) h)
  refine ⟨↥s, inferInstance, fun j => term β j.val,?_,?_⟩
  · intro j
    obtain ⟨P,ha,hb,hp⟩ := (Finset.mem_filter.mp j.property).2
    exact ⟨term_cont _ _,P,⟨ha,hb⟩,term_flip β hp⟩
  · have eq : (fun z : Twins g (shape h i) => ∑ j : ↥s, term β j.val z) = separated β h := by
      funext z
      exact Finset.sum_attach s (fun j => term β j z)
    rw [eq]
    exact he

variable [μ.IsHaarMeasure]

theorem affinity_bound : 1 - score μ β h i ≤ connection μ β h i :=
  comparison μ β h i (separated_cont β h) (separated_cancel μ β h (shape_time h i))

theorem decay (hb : 0 ≤ β) : 1 - score μ β h i ≤ estimate β h :=
  (affinity_bound μ β h i).trans (connection_le μ β h i hb)

theorem strong {b : ℝ} (hb : 0 ≤ b) (hr : rate b < 1) :
    ∃ H : ℕ, ∀ h : ℕ+, H ≤ h.val → ∀ β : ℝ, 0 ≤ β → β ≤ b →
      Physical.drop μ β (2*h.val) ≤ 1/1000 := by
  obtain ⟨H,hH⟩ := small hb hr (show (0:ℝ) < 1/60001 by norm_num)
  exact ⟨H,fun j hj t ht htb => affinity_test μ t j fun k =>
    (decay μ t j k ht).trans (hH j hj t ht htb)⟩

theorem exponential {b : ℝ} (hb : 0 ≤ b) (hr : rate b < 1) :
    ∃ s : ℕ, 2 ≤ s ∧ 0 < Pressure.rate s ∧ ∀ β : ℝ, 0 ≤ β → β ≤ b →
      ∀ H : ℕ, s ≤ H → 4 * Pressure.residual (Rect.logZ μ β 1) H <
        Real.exp (-Pressure.rate s * (2 * H)) := by
  obtain ⟨n,hn⟩ := strong μ hb hr
  let d : ℕ+ := ⟨n+1,by omega⟩
  have hs := Nat.le_mul_of_pos_right 2 d.property
  exact ⟨_,hs,Pressure.rate_pos hs,fun t ht htb _ hH =>
    Pressure.finite_seed μ t 1 hs hH (hn d (Nat.le_succ _) t ht htb)⟩

end Bond
