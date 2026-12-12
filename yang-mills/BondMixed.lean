import BondDensity
import OrbitAction
import BondTransition
import MirrorUnitary

/-! A plaquette split across the replicas has the Haar trace law whenever
its two opposite spatial edges are taken from different replicas. One
local gauge transformation inserts a freely chosen Haar variable. -/
noncomputable section
namespace Bond
open YangMills (GaugeGroup Axis timeAxis)
open MeasureTheory
open scoped WilsonCut Classical Matrix.Norms.Frobenius

variable {g : GaugeGroup} {l : Rect.Size}

private def twist (p : Rect.Site l) (v : g.image) (y : Rect.Site l) :=
  if p = y then v⁻¹ else 1

private def rotate (p : Rect.Site l) (v : g.image) (z : Twins g l) : Twins g l :=
  (z.1,Orbit.act (twist p v) z.2)

private theorem rotate_cont (p : Rect.Site l) :
    Continuous (fun w : g.image × Twins g l => rotate p w.1 w.2) := by
  have hc (y : Rect.Site l) : Continuous (fun w : g.image × Twins g l => twist p w.1 y) := by
    by_cases he : p = y
    · simp only [twist, if_pos he]
      exact continuous_fst.inv
    simp only [twist, if_neg he]
    exact continuous_const
  refine (continuous_snd.fst).prodMk (continuous_pi fun e => ?_)
  exact ((hc e.1).mul ((continuous_apply e).comp continuous_snd.snd)).mul
    (hc (Orbit.tip e)).inv

private theorem rotate_density (p : Rect.Site l) (β : ℝ) (v : g.image) (z : Twins g l) :
    density β (rotate p v z) = density β z := by
  simp only [rotate, density, Orbit.energy]

private theorem turn (a b c d v : g.image) :
    Mirror.w (a * (b * ((v⁻¹*c)⁻¹ * d⁻¹))) =
      Mirror.w ((d⁻¹ * (a * (b * c⁻¹))) * v) := by
  calc
    _ = Mirror.w (((a * (b * c⁻¹)) * v) * d⁻¹) := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    _ = _ := by
      rw [Mirror.w_swap]
      simp only [mul_assoc]

private theorem insert_haar (g : GaugeGroup) (hl : ∀ a, 2 ≤ (l a).val)
    (P : Rect.Edge l → Prop) (x : Rect.Site l) (ha : ¬ P (x,0))
    (hc : P (x + Pi.single timeAxis 1,0)) :
    ∃ p : Rect.Site l, ∀ z : Twins g l, ∃ a : g.image, ∀ v : g.image,
      Seam.observable (x,plane) (flipAt P (rotate p v z)).1 = Mirror.w (a*v) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := corners hl x
  have ht : x + Pi.single timeAxis 1 + Pi.single (0:Axis) 1 =
      x + Pi.single (0:Axis) 1 + Pi.single timeAxis 1 := add_right_comm _ _ _
  by_cases hd : P (x,timeAxis)
  · refine ⟨x, fun z => ⟨Rect.plaquette (flipAt P z).1 x 0 timeAxis, fun v => ?_⟩⟩
    change Mirror.w (Rect.plaquette (flipAt P (rotate x v z)).1 x 0 timeAxis) = _
    simp only [Rect.plaquette, flipAt, WilsonCut.splice, ha, hc, hd, rotate, Orbit.act,
      Orbit.tip, ht, twist, h₁, h₂, h₃, if_true, if_false, inv_one, one_mul, mul_one,
      mul_inv_rev, inv_inv, mul_assoc]
  let y := x + Pi.single timeAxis 1
  refine ⟨y, fun z => ?_⟩
  let U := (flipAt P z).1
  refine ⟨(U (x,timeAxis))⁻¹ * (U (x,0) *
    (U (x + Pi.single (0:Axis) 1,timeAxis) * (U (y,0))⁻¹)), fun v => ?_⟩
  change Mirror.w (Rect.plaquette (flipAt P (rotate y v z)).1 x 0 timeAxis) = _
  rw [← turn]
  simp only [Rect.plaquette, U, y, flipAt, WilsonCut.splice, ha, hc, hd, rotate, Orbit.act,
    Orbit.tip, ht, twist, h₄, h₅, if_true, if_false, inv_one, one_mul, mul_one]

variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

omit [IsProbabilityMeasure μ] in
private theorem haar_mean (F : ℝ → ℝ) (hF : Continuous F) (a : g.image) :
    (∫ v, F (Mirror.w (a*v)) ∂μ) = ∫ v, F (Mirror.w v) ∂μ := by
  have ht : Continuous (fun u : g.image => u.val.val) :=
    continuous_id.subtype_val.subtype_val
  have hw : Continuous (Mirror.w (g:=g)) :=
    continuous_const.sub ((Complex.continuous_re.comp ht.matrix_trace).div_const _)
  have hm := measurePreserving_mul_left μ a
  have he := integral_map (μ:=μ) hm.measurable.aemeasurable (hF.comp hw).aestronglyMeasurable
  rw [hm.map_eq] at he
  exact he.symm

theorem mixed (β : ℝ) (hl : ∀ a, 2 ≤ (l a).val) (P : Rect.Edge l → Prop)
    (x : Rect.Site l) (ha : ¬ P (x,0)) (hc : P (x + Pi.single timeAxis 1,0))
    (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ z, density β z * F (Seam.observable (x,plane) (flipAt P z).1)
      ∂(Rect.prior g l μ).prod (Rect.prior g l μ)) =
      (Rect.normalizer μ l β)^2 * ∫ v, F (Mirror.w v) ∂μ := by
  obtain ⟨p,hp⟩ := insert_haar g hl P x ha hc
  let ν := (Rect.prior g l μ).prod (Rect.prior g l μ)
  let f (z : Twins g l) := density β z * F (Seam.observable (x,plane) (flipAt P z).1)
  have hf : Continuous f := (density_cont g l β).mul
    (hF.comp ((Seam.observable_cont g (x,plane)).comp (WilsonCut.splice_continuous P)))
  have ht (v : g.image) : (∫ z, f (rotate p v z) ∂ν) = ∫ z, f z ∂ν := by
    have hm : MeasurePreserving (rotate p v) ν ν :=
      (MeasurePreserving.id (Rect.prior g l μ)).prod (Orbit.act_mp μ (twist p v))
    have he := integral_map (μ:=ν) hm.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hm.map_eq] at he
    exact he.symm
  have hs (z : Twins g l) :
      (∫ v, f (rotate p v z) ∂μ) = density β z * ∫ v, F (Mirror.w v) ∂μ := by
    obtain ⟨a,he⟩ := hp z
    simp only [f,rotate_density,he]
    rw [integral_const_mul, haar_mean μ F hF a]
  have hi : Integrable (fun w : g.image × Twins g l => f (rotate p w.1 w.2)) (μ.prod ν) :=
    (hf.comp (rotate_cont p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ v, ∫ z, f (rotate p v z) ∂ν ∂μ := by
      simp only [ht, integral_const, probReal_univ, one_smul]
      rfl
    _ = ∫ z, ∫ v, f (rotate p v z) ∂μ ∂ν :=
      integral_integral_swap (f:=fun v z => f (rotate p v z)) hi
    _ = _ := by
      simp only [hs]
      rw [integral_mul_const]
      exact congrArg (· * _) (density_integral μ β l)

end Bond
