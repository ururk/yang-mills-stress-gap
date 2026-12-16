import FrostMean
import FrostSeparate

/-! Opposite physical sections share at most a constant times their
three-dimensional volume in mutual information. The constant is
independent of the coupling once the side is at least log β. -/
noncomputable section
namespace Frost
open MeasureTheory Slice Balance
open YangMills (GaugeGroup timeAxis)
open scoped Classical WilsonCut

theorem axis_le (l : Rect.Size) (a : YangMills.Axis) :
    (l a).val ≤ Fintype.card (Rect.Site l) := by
  have hi : Function.Injective (fun v : ZMod (l a).val =>
      (Pi.single a v : Rect.Site l)) := by
    intro x y hxy
    simpa using congrFun hxy a
  simpa only [ZMod.card] using Fintype.card_le_of_injective _ hi

private theorem cancel {t v s u i m k w z b ρ : ℝ}
    (ht : 0 ≤ t) (hv : 0 ≤ v) (hb : 0 ≤ b) (hr : 0 ≤ ρ)
    (hn : u + 2*t*s ≤ 3*v) (he : (u+2*t*s)*z - w ≤ k*v)
    (hd : b/2*ρ ≤ k) (hm : s*(-z-b/2*ρ) ≤ m)
    (hp : u*(-z-b/2*ρ) + t*(i+2*m) + b*(ρ*v) ≤ -w) :
    t*i ≤ 2*k*v := by
  have h₁ := mul_le_mul_of_nonneg_left hm ht
  have h₂ := mul_le_mul_of_nonneg_right hn (show 0 ≤ b/2*ρ by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hd hv
  linarith only [hp,he,h₁,h₂,h₃]

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem information_volume {K β : ℝ} (hk : Budget μ K) (hb : 1 ≤ β)
    (h : ℕ+) (i : Fin 4) (hl : Real.log β ≤ 4 * (h.val:ℝ)) :
    ((2*h.val:ℕ):ℝ) * information μ β h i ≤ 2*K * Fintype.card (Rect.Site (shape h i)) := by
  have ht : Real.log β ≤ (shape h i timeAxis).val := by
    rw [shape_time]
    push_cast
    linarith only [hl]
  have hd := density_bound μ hk hb _ ht
  have hh : (shape h i timeAxis).val ≤ (shape h i 2).val := by
    rw [shape_time]
    exact width_le h i
  have hj := ht.trans (Nat.cast_le.mpr hh)
  obtain ⟨hn,hn'⟩ := sizes h i
  have hp := hk β hb (shape h i) (shape h i 2).val _ (shape h i 2).property
    (axis_le _ _) hj hn hn'
  have hr : 0 ≤ Orbit.density μ (shape h i) β :=
    div_nonneg (average_nonneg μ β _) (Nat.cast_nonneg _)
  have hβ := zero_le_one.trans hb
  let t := ((2*h.val:ℕ):ℝ)
  let n := ((temporal h i).card:ℝ) + 2*t*(spatial h i).card
  have he : (((temporal h i).card + 4*h.val * (spatial h i).card:ℕ):ℝ) = n := by
    unfold n t
    push_cast
    ring
  rw [he] at hp
  have hc : n ≤ 3*(Fintype.card (Rect.Site (shape h i)):ℝ) := by
    rw [← he]
    exact_mod_cast hn'
  exact cancel (Nat.cast_nonneg _) (Nat.cast_nonneg _) hβ hr hc hp hd
    (marginal_discount μ β h i hβ) (temporal_discount μ β h i hβ)

theorem information_area {K β : ℝ} (hk : Budget μ K) (hb : 1 ≤ β)
    (h : ℕ+) (i : Fin 4) (hl : Real.log β ≤ 4 * (h.val:ℝ)) :
    information μ β h i ≤ 32 * K * 2^i.val * ((2*h.val:ℕ):ℝ)^3 := by
  have ht : 0 < ((2*h.val:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) h.property)
  apply le_of_mul_le_mul_left _ ht
  refine (information_volume μ hk hb h i hl).trans_eq ?_
  rw [Balance.sites,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_ofNat]
  ring

theorem information_uniform :
    ∃ A : ℝ, 0 < A ∧ ∀ β ≥ 1, ∀ (h : ℕ+) (i : Fin 4), Real.log β ≤ 4 * (h.val:ℝ) →
      information μ β h i ≤ A * 2^i.val * ((2*h.val:ℕ):ℝ)^3 := by
  obtain ⟨K,hK,hk⟩ := budget μ
  exact ⟨32*K,by positivity,fun _ hb h i hl => information_area μ hk hb h i hl⟩

end Frost
