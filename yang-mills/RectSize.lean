import RectPerm
import PressureFaces

/-! A rectangular Wilson integral at one fixed bare coupling.
Box coordinates count strips, so each unit contains 2d lattice spacings.
The arbitrary extension at a zero coordinate is never used. -/
noncomputable section
namespace Rect
open YangMills (GaugeGroup Axis timeAxis)
open Pressure MeasureTheory
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) (β : ℝ) (d : ℕ+)

def sizes (x : Box) : Size := fun i =>
  ⟨2 * max (x i) 1 * d.val, Nat.mul_pos (by omega) d.property⟩

def logZ (x : Box) := Real.log (normalizer μ (sizes d x) β)

theorem positive [IsProbabilityMeasure μ] (l : Size) : 0 < normalizer μ l β := by
  have hc : Continuous (fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)) :=
    (continuous_const.mul (continuous_energy g l)).rexp
  unfold normalizer
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp [Function.support, (Real.exp_pos _).ne']

def oriented (x : Box) (i : Axis) : Size := (sizes d x) ∘ Equiv.swap timeAxis i

theorem orient_log [IsProbabilityMeasure μ] (x : Box) (i : Axis) :
    logZ μ β d x = Real.log (normalizer μ (oriented d x i) β) :=
  congrArg Real.log (normalizer_perm μ (sizes d x) β (Equiv.swap timeAxis i))

theorem length_eq {x : Box} (hx : cube 2 ≤ x) (i : Axis) :
    (oriented d x i timeAxis).val = 2 * x i * d.val := by
  have hi : 2 ≤ x i := hx i
  simp [oriented,sizes,max_eq_left (by omega : 1 ≤ x i)]

theorem sizes_mono {x y : Box} (h : x ≤ y) (i : Axis) :
    oriented d x i ≤ oriented d y i := by
  intro j
  have he := h (Equiv.swap timeAxis i j)
  change 2 * max (x (Equiv.swap timeAxis i j)) 1 * d.val ≤
    2 * max (y (Equiv.swap timeAxis i j)) 1 * d.val
  gcongr

theorem oriented_space {x y : Box} {i : Axis} (h : Along x y i) (a : Axis)
    (ha : a ≠ timeAxis) : oriented d x i a = oriented d y i a := by
  have hn : Equiv.swap timeAxis i a ≠ i := by
    exact fun he => ha ((Equiv.swap timeAxis i).injective (he.trans (Equiv.swap_apply_left ..).symm))
  apply Subtype.ext
  simp only [oriented,Function.comp_apply,sizes,h _ hn]

theorem on_cube {t : ℕ} (ht : 2 ≤ t) {L : ℕ+} (hL : L.val = 2*t) :
    sizes d (cube t) = fun _ => L * d := by
  funext i
  apply Subtype.ext
  change 2 * max t 1 * d.val = L.val*d.val
  rw [max_eq_left (by omega), hL]

end Rect
