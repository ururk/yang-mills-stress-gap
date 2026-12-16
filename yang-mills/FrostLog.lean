import FrostBase

/-! A logarithmic bound on the cost of a single link. Only the
links omitted when opening the time direction need this bound. -/
noncomputable section
namespace Frost
open MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped Classical WilsonCut Matrix.Norms.Frobenius

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem log_z :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ β ≥ 1, -Real.log (z μ (24*β)) ≤ A+B*Real.log β := by
  obtain ⟨c,hc,d,hball⟩ := Orbit.power_ball μ
  have hc' : c ≤ 1 := by simpa using (hball 1 zero_lt_one le_rfl).trans (by simp : _ ≤ (1:ℝ))
  refine ⟨24-Real.log c,d,by linarith only [Real.log_nonpos hc.le hc'],by positivity,?_⟩
  intro β hb
  have hβ := zero_lt_one.trans_le hb
  let S := {v : g.image | Mirror.w v < β⁻¹}
  have hm : MeasurableSet S := by
    have hh := (Orbit.explicit_neighborhood g (show 0 < 96/β by positivity)).1.measurableSet
    simpa only [S,show 96/β/96 = β⁻¹ by field_simp] using hh
  have hw : Integrable (fun v => Real.exp (-(24*β) * Mirror.w v)) μ :=
    Slice.compact_int (weight_cont g _)
  have he : c * (β⁻¹)^d * Real.exp (-24) ≤ z μ (24*β) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (hball _ (inv_pos.mpr hβ) (inv_le_one_of_one_le₀ hb)) (Real.exp_pos _).le) ?_
    change μ.real S * Real.exp (-24) ≤ _
    rw [← smul_eq_mul,← setIntegral_const]
    refine le_trans (setIntegral_mono_on integrableOn_const hw.integrableOn hm ?_)
      (setIntegral_le_integral hw (ae_of_all _ fun _ => (Real.exp_pos _).le))
    intro v hv
    have hv' : Mirror.w v < β⁻¹ := hv
    have hf := mul_le_mul_of_nonneg_left hv'.le hβ.le
    rw [mul_inv_cancel₀ hβ.ne'] at hf
    exact Real.exp_le_exp.mpr (by linarith only [hf])
  have ht := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hc.ne' (by positivity),
    Real.log_pow,Real.log_inv,Real.log_exp] at ht
  linarith only [ht]

theorem time_le (l : Rect.Size) : (l timeAxis).val ≤ Fintype.card (Rect.Site l) := by
  have hi : Function.Injective (fun v : ZMod (l timeAxis).val =>
      (Pi.single timeAxis v : Rect.Site l)) := by
    intro x y hxy
    simpa using congrFun hxy timeAxis
  simpa only [ZMod.card] using Fintype.card_le_of_injective _ hi

theorem residue {n V L : ℕ} (hV : L ≤ V)
    (hn : (3*V-n)*L ≤ 3*V) (hn' : n ≤ 3*V) :
    (3*(V:ℝ)+1-n) * L ≤ 4*V ∧ 0 ≤ 3*(V:ℝ)+1-n := by
  have hj : ((3*V-n:ℕ):ℝ) * L ≤ 3*V := by exact_mod_cast hn
  rw [Nat.cast_sub hn',Nat.cast_mul,Nat.cast_ofNat] at hj
  have ht : (n:ℝ) ≤ 3*V := by exact_mod_cast hn'
  have hv : (L:ℝ) ≤ V := by exact_mod_cast hV
  constructor <;> linarith only [hj,ht,hv]

end Frost
