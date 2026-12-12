import PressureTarget

/-! Read the fixed-scale test in lattice units. This version permits
arbitrary seed integers t, with no divisibility relation to the mesh. -/
noncomputable section
namespace Physical
open Filter YangMills MeasureTheory Pressure Real

variable {g : GaugeGroup} (μ : Measure g.image) (β : ℝ) (d : ℕ+)

/-- Physical half side t / D, where D is the lattice denominator.
The two side lengths in lattice units are 2t and 4t. -/
def drop (t : ℕ) := test (Rect.logZ μ β 1) t

private lemma rescale_box {x : Box} (hx : cube 2 ≤ x) :
    Rect.logZ μ β d x = Rect.logZ μ β 1 (fun i => x i * d.val) := by
  have hs : Rect.sizes d x = Rect.sizes 1 (fun i => x i * d.val) := by
    funext i
    apply Subtype.ext
    have ha : 2 ≤ x i := hx i
    have hb : 2 ≤ x i * d.val := ha.trans (Nat.le_mul_of_pos_right _ d.property)
    simp [Rect.sizes,max_eq_left (by omega : 1 ≤ x i),max_eq_left (by omega : 1 ≤ x i*d.val),
      mul_assoc]
  unfold Rect.logZ
  rw [hs]

lemma scale_test {s : ℕ} (hs : 2 ≤ s) :
    test (Rect.logZ μ β d) s = drop μ β (s*d.val) := by
  unfold drop test
  rw [rescale_box μ β d (x:=cube s) (fun _ => hs),
    rescale_box μ β d (x:=cube (2*s)) (fun _ => show 2 ≤ 2*s by omega)]
  simp only [cube,mul_assoc]
  rfl

lemma scale_ratio {H : ℕ} (hH : 2 ≤ H) :
    Pressure.residual (Rect.logZ μ β d) H =
      Pressure.residual (Rect.logZ μ β 1) (H*d.val) := by
  have hx : cube 2 ≤ cube H := fun _ => hH
  have hm (k) : (fun i => frame H k i * d.val) = frame (H*d.val) k := by
    funext i
    simp only [frame,cube,Function.update_apply]
    split
    · ring
    rfl
  unfold Pressure.residual
  rw [rescale_box μ β d hx, rescale_box μ β d (hx.trans (frame_start (by decide : 1 ≤ 2) H)),
      rescale_box μ β d (hx.trans (frame_start (by decide : 1 ≤ 3) H)), hm,hm]
  rfl

def speed (K : ℝ) : ℝ := Real.log 2 / (4*K)

theorem speed_pos {K : ℝ} (hk : 0 < K) : 0 < speed K :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem bounded_test [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {K : ℝ} (hk : 0 < K) {H t : ℕ} (hH : 2 ≤ H) (hK : K ≤ H)
    (ht : 2 ≤ t) (hle : (t:ℝ) ≤ K * d.val) (hu : drop μ β t ≤ 1/1000) :
    4 * Pressure.residual (Rect.logZ μ β d) H < exp (-speed K * (2 * H)) := by
  have htd : t ≤ H*d.val := by
    exact_mod_cast hle.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))
  have hr : speed K ≤ Pressure.rate t * d.val := by
    have htp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
    unfold speed Pressure.rate
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hle (Real.log_pos (by norm_num : (1:ℝ)<2)).le]
  rw [scale_ratio μ β d hH]
  apply (finite_seed μ β 1 ht htd hu).trans_le
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_mul]
  nlinarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg H)]

end Physical
