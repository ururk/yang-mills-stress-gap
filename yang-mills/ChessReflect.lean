import ChessFold
import ChessAction
import ChessMirror
import ChessPerm

/-! Reflection positivity compares a marked pattern with the two patterns
obtained by reflecting its halves. The reflection cuts between cells. -/
noncomputable section
namespace Chess
open MeasureTheory
open YangMills (Axis timeAxis GaugeGroup)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

def half (t : ℝ) (s : Pattern l) (U : Rect.Configuration g l) :=
  Real.exp (t * ∑ x : Rect.Site l, if side timeAxis x then
    (if s x then cell x U else 0) else 0)

def stitch (s r : Pattern l) : Pattern l :=
  fun x => if side timeAxis x then s x else r (reverse timeAxis x)

theorem half_cont (g : GaugeGroup) (t : ℝ) (s : Pattern l) :
    Continuous (half (g:=g) t s) := by
  refine (continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)).rexp
  by_cases hx : side timeAxis x ∧ s x = true
  · simp only [hx.1,hx.2,if_true]
    exact cell_cont _ _
  by_cases hy : side timeAxis x
  · simp only [hy,if_true,show s x ≠ true from fun h => hx ⟨hy,h⟩]
    exact continuous_const
  · simp only [hy,if_false]
    exact continuous_const

theorem half_local (g : GaugeGroup) (t : ℝ) (s : Pattern l)
    (hl : Even (l timeAxis).val) : Mirror.Local Mirror.agree (half (g:=g) t s) := by
  intro U V he
  unfold half
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : side timeAxis x
  · simp only [cell_local hl x hx U V he]
  · simp only [hx,if_false]

variable (μ : Measure g.image) (β t : ℝ)

theorem stitch_form (hl : Even (l timeAxis).val) (s r : Pattern l) :
    Mirror.form (Rect.prior g l μ) (Seam.base β) Rect.timeMirrorLinks
      (half t s) (half t r) = tilted μ β t (stitch s r) := by
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only [half]
  rw [← Real.exp_add,← mul_add,← Finset.sum_add_distrib]
  refine congrArg (fun v => Real.exp (-β * Rect.wilsonEnergy U) * Real.exp (t * v)) ?_
  conv_rhs => rw [bill,partition hl]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : side timeAxis x
  · simp [stitch,hx,other hl,twice,cell_mirror]
  · simp [hx]

variable [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem tilted_time (hl : Even (l timeAxis).val) (s : Pattern l) :
    (tilted μ β t s)^2 ≤
      tilted μ β t (copy timeAxis true s) * tilted μ β t (copy timeAxis false s) := by
  let r := s ∘ reverse timeAxis
  have h := Mirror.form_cs (Mirror.rect_rp μ β hl) (Seam.base_cont g l β)
    (half_cont g t s) (half_local g t s hl) (half_cont g t r) (half_local g t r hl)
  have hsr : stitch s r = s := by
    funext x
    simp [stitch,r,twice]
  have hss : stitch s s = copy timeAxis true s := by
    funext x
    simp [stitch,copy]
  have hrr : stitch r r = copy timeAxis false s := by
    funext x
    by_cases hx : side timeAxis x <;> simp [stitch,r,copy,hx,twice]
  rwa [stitch_form μ β t hl,stitch_form μ β t hl,stitch_form μ β t hl,hsr,hss,hrr] at h

theorem tilted_double {a : Axis} (hl : Even (l a).val) (s : Pattern l) :
    (tilted μ β t s)^2 ≤ tilted μ β t (copy a true s) * tilted μ β t (copy a false s) := by
  let π := Equiv.swap timeAxis a
  have he : Even ((l ∘ π) timeAxis).val := by simpa [π] using hl
  have ha : π.symm a = timeAxis := by simp [π]
  rw [← tilted_spin μ β t π s,← tilted_spin μ β t π (copy a true s),
      ← tilted_spin μ β t π (copy a false s),spin_copy,spin_copy,ha]
  exact tilted_time μ β t he _

end Chess
