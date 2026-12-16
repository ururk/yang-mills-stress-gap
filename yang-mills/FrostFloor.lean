import FrostBase

/-! A spanning tree removes one Haar integral for each nonroot vertex.
Each surviving link occurs with multiplicity six in the face sum, even
when periodicity identifies different sides of a plaquette. -/
noncomputable section
namespace Frost
open MeasureTheory
open YangMills (GaugeGroup Axis Directions)
open scoped WilsonCut Classical Matrix.Norms.Frobenius

variable {g : GaugeGroup} {l : Rect.Size}

private theorem dir_sum (f : Axis → ℝ) :
    (∑ d : Directions, (f d.val.1 + f d.val.2)) = 3 * ∑ i, f i := by
  let uses (d : Directions) (i : Axis) := d.val.1 = i ∨ d.val.2 = i
  have hc (i : Axis) : (Finset.univ.filter (fun d => uses d i)).card = 3 := by
    fin_cases i <;> decide
  have hs (d : Directions) : f d.val.1 + f d.val.2 = ∑ i, if uses d i then f i else 0 := by
    have he : Finset.univ.filter (uses d) = {d.val.1,d.val.2} := by
      ext i
      simp [uses,eq_comm]
    rw [← Finset.sum_filter, he, Finset.sum_insert (Finset.notMem_singleton.mpr d.property.ne), Finset.sum_singleton]
  simp_rw [hs]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, hc, nsmul_eq_mul]
  norm_num

private theorem face_bound (u v w y : g.image) :
    Mirror.w (u * (v * (w⁻¹ * y⁻¹))) ≤
      4 * (Mirror.w u + Mirror.w v + Mirror.w w + Mirror.w y) := by
  rw [← mul_assoc u v]
  have h := Mirror.w_mul w⁻¹ y⁻¹
  rw [Mirror.w_inv, Mirror.w_inv] at h
  linarith only [h, Mirror.w_mul u v, Mirror.w_mul (u*v) (w⁻¹*y⁻¹)]

theorem link_bound (U : Rect.Configuration g l) :
    Rect.wilsonEnergy U ≤ 24 * ∑ e : Rect.Edge l, Mirror.w (U e) := by
  let f (i : Axis) (x : Rect.Site l) := Mirror.w (U (x,i))
  let F (i : Axis) := ∑ x, f i x
  have hs (i j : Axis) : (∑ x, f i (x + Pi.single j 1)) = F i :=
    Fintype.sum_equiv (Equiv.addRight (Pi.single j 1)) _ _ fun _ => rfl
  change (∑ p : Rect.Site l × Directions, Mirror.w (Rect.plaquette U p.1 p.2.val.1 p.2.val.2))
    ≤ 24 * ∑ e : Rect.Site l × Axis, Mirror.w (U e)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  calc
    _ ≤ ∑ d : Directions, 8 * (F d.val.1 + F d.val.2) := by
      refine Finset.sum_le_sum fun d _ => ?_
      let i := d.val.1
      let j := d.val.2
      calc
        _ ≤ ∑ x, 4 * (f i x + f j (x + Pi.single i 1) +
            f i (x + Pi.single j 1) + f j x) := Finset.sum_le_sum fun x _ => face_bound _ _ _ _
        _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, hs, hs]
          change 4 * (F i + F j + F i + F j) = 8 * (F i + F j)
          ring
    _ = _ := by
      rw [← Finset.mul_sum, dir_sum]
      change 8 * (3 * ∑ i, F i) = 24 * ∑ i, F i
      ring

private theorem cost_one : Mirror.w (1:g.image) = 0 := by
  have hn : ((g.n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  change 1 - (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re /
    ((g.n+1 : ℕ) : ℝ) = 0
  rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re, div_self hn, sub_self]

variable (μ : Measure g.image) [IsProbabilityMeasure μ]

private theorem free_integral (t : ℝ) (T : Finset (Rect.Edge l)) :
    (∫ U : Rect.Configuration g l, Real.exp (-t * ∑ e, Mirror.w (Orbit.clip T U e))
      ∂(Rect.prior g l μ)) = z μ t ^ (Tᶜ).card := by
  let f (e : Rect.Edge l) (v : g.image) := Real.exp (-t * Mirror.w (if e ∈ T then 1 else v))
  have hs (U : Rect.Configuration g l) :
      Real.exp (-t * ∑ e, Mirror.w (Orbit.clip T U e)) = ∏ e, f e (U e) := by
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun e _ => by
      by_cases he : e ∈ T <;> simp [f,Orbit.clip,WilsonCut.splice,he]
  simp_rw [hs]
  rw [integral_fintype_prod_eq_prod (E:=fun _ : Rect.Edge l => g.image) (μ:=fun _ => μ) f,
    ← Finset.prod_mul_prod_compl T]
  have h₁ : (∏ e ∈ T, ∫ v, f e v ∂μ) = 1 := by
    exact Finset.prod_eq_one fun e he => by simp [f,he,cost_one]
  rw [h₁, one_mul, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun e he => by simp only [f, if_neg (Finset.mem_compl.mp he), z]

theorem floor_bound [μ.IsHaarMeasure] {β : ℝ} (hb : 0 ≤ β) (l : Rect.Size) :
    z μ (24 * β)^(3*Fintype.card (Rect.Site l)+1) ≤ Rect.normalizer μ l β := by
  obtain ⟨T, ht, hc⟩ := Orbit.spanning l
  have he : (Tᶜ).card = 3*Fintype.card (Rect.Site l)+1 := by
    rw [Finset.card_compl, Fintype.card_prod, show Fintype.card Axis = 4 by decide]
    omega
  have hi : Integrable (fun U : Rect.Configuration g l =>
      Real.exp (-β * Rect.wilsonEnergy (Orbit.clip T U))) (Rect.prior g l μ) :=
    Slice.compact_int (continuous_const.mul ((Rect.continuous_energy g l).comp (Orbit.clip_cont T))).rexp
  rw [← he, ← free_integral, Orbit.normalizer_fix μ β ht]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) hi
    (ae_of_all _ fun U => Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left (link_bound (Orbit.clip T U)) hb]

end Frost
