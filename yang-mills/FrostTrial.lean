import FrostAverages

/-! Separate each marginal's relative entropy from the dependence
of the two sections. Trial densities can use distinct sets of links. -/
noncomputable section
namespace Frost
open MeasureTheory Slice Balance
open YangMills (GaugeGroup timeAxis)
open scoped Classical WilsonCut

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [TopologicalSpace.MetrizableSpace X] [BorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
  {v : X → X → ℝ}

theorem compare_row (hv : State ν v) {R : X → ℝ} (hc : Continuous R)
    (hp : ∀ x, 0 < R x) (hr : (∫ x, R x ∂ν) = 1) :
    (∫ x, ∫ y, (v x y)^2 * Real.log (R x) ∂ν ∂ν) ≤ marginalKL ν v := by
  let p (x : X) := (row ν v x)^2
  have hh : Continuous p := (row_cont hv).pow 2
  have hpos (x) : 0 < p x := pow_pos (row_pos hv x) 2
  have hi : Integrable (fun x => p x * Real.log (p x)) ν :=
    compact_int (hh.mul (hh.log fun x => (hpos x).ne'))
  have he (x) : (∫ y, (v x y)^2 * Real.log (R x) ∂ν) = p x * Real.log (R x) := by
    rw [integral_mul_const,← row_sq hv]
  have hs : Integrable (fun x => p x * Real.log (p x) + R x) ν := hi.add (compact_int hc)
  simp_rw [he]
  calc
    _ ≤ ∫ x, p x * Real.log (p x) + R x - p x ∂ν :=
      integral_mono (compact_int (hh.mul (hc.log fun x => (hp x).ne')))
        (hs.sub (compact_int hh)) (fun x => entropy_test (hpos x) (hp x))
    _ = _ := by
      rw [integral_sub hs (compact_int hh),
        integral_add hi (compact_int hc),hr,show (∫ x, p x ∂ν) = 1 from row_norm hv,add_sub_cancel_right]
      rfl

end

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  (β : ℝ) (h : ℕ+) (i : Fin 4)

theorem marginal_test {R : Rect.Configuration g (shape h i) → ℝ} (hc : Continuous R)
    (hp : ∀ U, 0 < R U) (hn : (∫ U, R U ∂prior μ h i) = 1)
    (hl : ∀ x x', (∀ e, Rect.atSlice h.val e → x e = x' e) → R x = R x') :
    Orbit.expect μ β (fun U => Real.log (R U)) ≤ single μ β h i := by
  have ht := hc.log fun U => (hp U).ne'
  have hr := physical_joint μ β h (shape_time h i) (A:=fun x _ => Real.log (R x))
    (ht.comp continuous_fst) (fun x x' _ _ hx _ => congrArg Real.log (hl x x' hx))
  rw [← translate μ β (Rect.center (shape h i) h.val (1 : Fin 2)) _ ht]
  exact le_trans hr.ge (compare_row (state μ β h i) hc hp hn)

def batch (U : Rect.Configuration g (shape h i)) :=
  ∏ j : Fin (2*h.val), likelihood μ β h i (Mirror.shift (Mirror.offset (shape h i) (j.val+2)) U)

theorem batch_cont : Continuous (batch μ β h i) :=
  continuous_finsetProd _ fun _ _ => (likelihood_cont μ β h i).comp
    (continuous_pi fun _ => continuous_apply _)

theorem batch_pos (U : Rect.Configuration g (shape h i)) : 0 < batch μ β h i U :=
  Finset.prod_pos fun _ _ => pow_pos ((state μ β h i).pos _ _) _

theorem batch_norm : (∫ U, batch μ β h i U ∂prior μ h i) = 1 := by
  have hv := state μ β h i
  exact pack μ h i (A:=fun x y => amplitude μ β h i x y ^ 2)
    (joint_cont hv) (local_eq μ β h i) (joint_norm hv)

theorem batch_mean : Orbit.expect μ β (fun U => Real.log (batch μ β h i U)) =
    ((2*h.val:ℕ):ℝ) * (information μ β h i + 2 * single μ β h i) := by
  rw [← log_mean]
  exact average_log μ β (likelihood_cont μ β h i) (fun _ => pow_pos ((state μ β h i).pos _ _) _)
    (fun j : Fin (2*h.val) => Mirror.offset (shape h i) (j.val+2))

theorem trial_test {T : Rect.Configuration g (shape h i) → ℝ} (hc : Continuous T)
    (hp : ∀ U, 0 < T U) (hn : (∫ U, T U * batch μ β h i U ∂prior μ h i) = 1) :
    Orbit.expect μ β (fun U => Real.log (T U)) +
      ((2*h.val:ℕ):ℝ) * (information μ β h i + 2 * single μ β h i) +
      β * (Orbit.density μ (shape h i) β * Fintype.card (Rect.Site (shape h i))) ≤
        -Real.log (Rect.normalizer μ (shape h i) β) := by
  have ht : Continuous (fun U => T U * batch μ β h i U) := hc.mul (batch_cont μ β h i)
  have hv := trial (Rect.continuous_energy g (shape h i)) ht
    (fun U => mul_pos (hp U) (batch_pos μ β h i U)) hn β
  dsimp only at hv
  simp_rw [Real.log_mul (hp _).ne' (batch_pos μ β h i _).ne'] at hv
  rw [← batch_mean,← expect_add μ β (hc.log fun U => (hp U).ne')
    ((batch_cont μ β h i).log fun U => (batch_pos μ β h i U).ne'),
    Orbit.density,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
  exact hv

end Frost
