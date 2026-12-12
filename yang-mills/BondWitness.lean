import BondTarget
import BondMean
import BondMixed

/-! A fixed exchange produces a Haar plaquette. The difference of a
test on that plaquette before and after exchange detects a mismatch
with the two-copy Wilson law. -/
noncomputable section
namespace Bond
open MeasureTheory Slice
open YangMills (GaugeGroup)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

theorem flip_twice {E X : Type} (P : E → Prop) (z : Pair E X) :
    flipAt P (flipAt P z) = z := by
  apply Prod.ext <;> funext e <;> by_cases he : P e <;>
    simp [flipAt, WilsonCut.splice, he]

theorem flip_cont {E X : Type} [TopologicalSpace X] (P : E → Prop) :
    Continuous (flipAt (X:=X) P) :=
  (WilsonCut.splice_continuous P).prodMk ((WilsonCut.splice_continuous P).comp
    (continuous_snd.prodMk continuous_fst))

variable (μ : Measure g.image) [IsProbabilityMeasure μ]

theorem antisymmetric {u : Twins g l → ℝ} (hu : Continuous u)
    {P : Rect.Edge l → Prop} (he : ∀ z, u (flipAt P z) = u z)
    {a : Twins g l → ℝ} (ha : Continuous a) :
    (∫ z, u z * (a z - a (flipAt P z)) ∂prior₂ g l μ) = 0 := by
  have hm : MeasurePreserving (flipAt P) (prior₂ g l μ) (prior₂ g l μ) := flip_mp μ P
  have hi : Continuous (fun z => u z * a z) := hu.mul ha
  have hj : Continuous (fun z => u z * a (flipAt P z)) := hu.mul (ha.comp (flip_cont P))
  have hx := integral_map (μ:=prior₂ g l μ) hm.measurable.aemeasurable hi.aestronglyMeasurable
  rw [hm.map_eq] at hx
  simp only [he] at hx
  simp_rw [mul_sub]
  rw [integral_sub (compact_int hi) (compact_int hj), hx, sub_self]

variable [μ.IsHaarMeasure] (β : ℝ)

theorem witness (h : ℕ+) (i : Fin 4) {u : Twins g (shape h i) → ℝ} (hu : Piecewise h u)
    {k : ℝ} (hk : 0 ≤ k) (F : ℝ → ℝ) (hc : Continuous F)
    (hb : ∀ t, 0 ≤ t → 0 ≤ F t ∧ F t ≤ 1) (ht : ∀ t, 0 ≤ t → 1 - k*t ≤ F t) :
    ∃ f : Twins g (shape h i) → ℝ, Continuous f ∧ (∀ z, |f z| ≤ 1) ∧
      (∫ z, u z * f z ∂prior₂ g (shape h i) μ) = 0 ∧
      (∫ z, density β z * (1 - f z) ∂prior₂ g (shape h i) μ) ≤
        (Rect.normalizer μ (shape h i) β)^2 *
          (k * Orbit.density μ (shape h i) β + ∫ v, F (Mirror.w v) ∂μ) := by
  obtain ⟨hu,P,⟨ha,hb'⟩,he⟩ := hu
  obtain ⟨x,hx,hy⟩ := transition h i P ha hb'
  let l := shape h i
  let p : Face l := (x,plane)
  let ν := prior₂ g l μ
  let a (z : Twins g l) := F (Seam.observable p z.1)
  have ac : Continuous a := hc.comp ((Seam.observable_cont g p).comp continuous_fst)
  have ab (z : Twins g l) : 0 ≤ a z ∧ a z ≤ 1 := hb _ (Mirror.face_nonneg p z.1)
  refine ⟨fun z => a z - a (flipAt P z),ac.sub (ac.comp (flip_cont P)),?_,
    antisymmetric μ hu he ac,?_⟩
  · intro z
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (ab _).1).trans (ab _).2,
      (sub_le_self _ (ab _).1).trans (ab _).2⟩
  have hd := density_cont g l β
  have hi : Integrable (fun z => density β z * Seam.observable p z.1) ν :=
    compact_int (hd.mul ((Seam.observable_cont g p).comp continuous_fst))
  have hj : Integrable (fun z => density β z * a (flipAt P z)) ν :=
    compact_int (hd.mul (ac.comp (flip_cont P)))
  have hz := mixed μ β (sides h i) P x hx hy F hc
  calc
    _ ≤ ∫ z, k * (density β z * Seam.observable p z.1) + density β z * a (flipAt P z) ∂ν := by
      refine integral_mono (compact_int (hd.mul (continuous_const.sub
        (ac.sub (ac.comp (flip_cont P))))) ) ((hi.const_mul k).add hj) ?_
      intro z
      have hn : 0 ≤ density β z := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hf : 1 - k*Seam.observable p z.1 ≤ a z := ht _ (Mirror.face_nonneg p z.1)
      change density β z * (1 - (a z - a (flipAt P z))) ≤
        k * (density β z * Seam.observable p z.1) + density β z * a (flipAt P z)
      linarith only [mul_le_mul_of_nonneg_left hf hn]
    _ ≤ _ := by
      rw [integral_add (hi.const_mul k) hj, integral_const_mul, mul_add, mul_left_comm _ k]
      exact add_le_add (mul_le_mul_of_nonneg_left (mean_face μ β p) hk) hz.le

end Bond
