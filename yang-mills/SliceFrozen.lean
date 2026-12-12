import SliceTerminal
import SliceFreeze

/-! Freezing two families of spatial links in the physical Wilson law.
The product Haar law has full support, so continuous test identities
determine the value of a pinned density at every boundary assignment. -/
noncomputable section
namespace Slice
open MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped Classical WilsonCut

private theorem same_density {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (η : Measure Y) [IsProbabilityMeasure η]
    [η.IsOpenPosMeasure] {p q : Y → ℝ} (hp : Continuous p) (hq : Continuous q)
    (he : (∫ y, p y * (p y - q y) ∂η) = ∫ y, q y * (p y - q y) ∂η) :
    p = q := by
  have hd : Continuous (fun y => p y - q y) := hp.sub hq
  have hi : (∫ y, (p y - q y)^2 ∂η) = 0 := by
    simp_rw [sq, sub_mul]
    refine (integral_sub (μ:=η) (compact_int (hp.mul hd)) (compact_int (hq.mul hd))).trans ?_
    exact sub_eq_zero.mpr he
  have ha := (integral_eq_zero_iff_of_nonneg
    (fun y => sq_nonneg (p y - q y)) (compact_int (hd.pow 2))).mp hi
  apply (hp.ae_eq_iff_eq η hq).mp
  filter_upwards [ha] with y hy
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy)

private theorem determine {Y Z : Type}
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace.MetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (η : Measure Y) [IsProbabilityMeasure η] [η.IsOpenPosMeasure]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (r : Y → Y → Prop) (T : Z → Y) (fill : Y → Z → Z)
    (ht : Continuous T) (hf : Continuous (Function.uncurry fill))
    (hm : MeasurePreserving (Function.uncurry fill) (η.prod ν) ν)
    (hs : ∀ y y', r y y' → ∀ z, fill y z = fill y' z)
    (hr : ∀ y z, r (T (fill y z)) y)
    {p : Y → ℝ} {q : Z → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hl : ∀ y y', r y y' → p y = p y')
    (ha : ∀ f : Y → ℝ, Continuous f → (∀ y y', r y y' → f y = f y') →
      (∫ y, p y * f y ∂η) = ∫ z, q z * f (T z) ∂ν) (y : Y) :
    p y = ∫ z, q (fill y z) ∂ν := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  let b (u : Y) := ∫ z, q (fill u z) ∂ν
  have hb : Continuous b := integral_cont ν (f := fun u z => q (fill u z)) (hq.comp hf)
  let f (u : Y) := p u - b u
  have hc : Continuous f := hp.sub hb
  have hl' (u u' : Y) (hu : r u u') : f u = f u' := by
    simp only [f, b, hl u u' hu, hs u u' hu]
  let g (z : Z) := q z * f (T z)
  have hg : Continuous g := hq.mul (hc.comp ht)
  have him := integral_map (μ := η.prod ν) hm.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hm.map_eq] at him
  have hprod := integral_prod (μ := η) (ν := ν) (fun w => g (fill w.1 w.2))
    (compact_int (hg.comp hf))
  suffices pp : p = b from congrFun pp y
  apply same_density η hp hb
  refine (ha f hc hl').trans ((him.trans hprod).trans ?_)
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hfix (z : Z) : g (fill u z) = q (fill u z) * f u := by
    unfold g
    rw [hl' _ _ (hr u z)]
  simp only [hfix, integral_mul_const]
  rfl

variable {g : GaugeGroup} {l : Rect.Size}

theorem freeze_mp (μ : Measure g.image) [IsProbabilityMeasure μ]
    (h : ℕ+) (s t : Finset (Rect.Edge l)) :
    MeasurePreserving (Function.uncurry (freeze (g:=g) h s t))
      ((law (Rect.Edge l) μ).prod (Rect.prior g l μ)) (Rect.prior g l μ) := by
  let ν := Rect.prior g l μ
  have ht := (WilsonCut.resample μ (· ∈ t)).comp
    (Measure.measurePreserving_swap (μ:=ν) (ν:=ν))
  have hs := WilsonCut.resample μ (fun e : Rect.Edge l => Rect.back h.val (1 : Fin 2) e ∈ s)
  have hr := Mirror.translate_mp μ (-(Rect.center l h.val (1 : Fin 2)))
  have hm := hs.comp (Measure.measurePreserving_swap.comp
    ((hr.prod ht).comp (measurePreserving_prodAssoc ν ν ν)))
  change MeasurePreserving (fun u => freeze h s t u.1 u.2) ((ν.prod ν).prod ν) ν
  convert hm using 1
  funext u e
  change freeze h s t u.1 u.2 e = WilsonCut.splice
    (fun e : Rect.Edge l => Rect.back h.val (1 : Fin 2) e ∈ s)
    (WilsonCut.splice (· ∈ t) u.2 u.1.2)
    (fun e => u.1.1 (e.1 + -Rect.center l h.val (1 : Fin 2), e.2)) e
  simp only [freeze, WilsonCut.splice, Rect.back, sub_eq_add_neg]
  split_ifs <;> rfl

private def agrees {I X : Type} (s t : Finset I) (z w : Pair I X) :=
  (∀ e ∈ s, z.1 e = w.1 e) ∧ (∀ e ∈ t, z.2 e = w.2 e)

private theorem pin_test {I X : Type} [Fintype I] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s t : Finset I)
    {p f : Pair I X → ℝ} (hp : Continuous p) (hf : Continuous f)
    (hl : ∀ y y', agrees s t y y' → f y = f y') :
    (∫ z, pin μ p s t z * f z ∂law I μ) = ∫ z, p z * f z ∂law I μ := by
  have hc : Continuous (fun z => p z * f z) := hp.mul hf
  refine Eq.trans ?_ (pin_integral μ hc s t)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have he (w : Pair I X) : f (mix s t z w) = f z := by
    apply hl
    constructor <;> intro e he <;> simp [mix, WilsonCut.splice, he]
  simp only [pin, he, integral_mul_const]

private theorem pin_agrees {I X : Type} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) (p : Pair I X → ℝ) (s t : Finset I)
    (z w : Pair I X) (ha : agrees s t z w) :
    pin μ p s t z = pin μ p s t w := by
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  apply congrArg p
  apply Prod.ext
  · funext e
    by_cases h : e ∈ s
    · simp [mix, WilsonCut.splice, h, ha.1 e h]
    simp [mix, WilsonCut.splice, h]
  · funext e
    by_cases h : e ∈ t
    · simp [mix, WilsonCut.splice, h, ha.2 e h]
    simp [mix, WilsonCut.splice, h]

theorem separate (h : ℕ+) (hl : (l timeAxis).val = 2*2*h.val)
    (s t : Finset (Rect.Edge l)) (hs : ∀ e ∈ s, Rect.atSlice h.val e)
    (ht : ∀ e ∈ t, Rect.atSlice h.val e) (e : Rect.Edge l) (he : e ∈ t) :
    Rect.back h.val (1 : Fin 2) e ∉ s := by
  intro hb
  have hx := ZMod.val_injective _ ((hs _ hb).1.trans (ht _ he).1.symm)
  change e.1 timeAxis - Rect.center l h.val (1 : Fin 2) timeAxis = e.1 timeAxis at hx
  have hz := sub_eq_self.mp hx
  have hc : Rect.center l h.val (1 : Fin 2) timeAxis =
      ((2*h.val : ℕ) : ZMod (l timeAxis).val) := by simp [Rect.center]
  rw [hc] at hz
  have hv := ZMod.val_natCast_of_lt (show 2*h.val < (l timeAxis).val by
    rw [hl]
    exact Nat.mul_lt_mul_of_pos_right (by decide) h.property)
  rw [hz, ZMod.val_zero] at hv
  exact (Nat.mul_pos (by decide : 0 < 2) h.property).ne hv

private theorem reads_freeze (h : ℕ+) (hl : (l timeAxis).val = 2*2*h.val)
    (s t : Finset (Rect.Edge l)) (hs : ∀ e ∈ s, Rect.atSlice h.val e)
    (ht : ∀ e ∈ t, Rect.atSlice h.val e)
    (z : Pair (Rect.Edge l) g.image) (U : Rect.Configuration g l) :
    agrees s t (Rect.view h.val (1:Fin 2) (freeze h s t z U),
      Rect.view h.val (0:Fin 2) (freeze h s t z U)) z := by
  constructor
  · intro e he
    simp [Rect.view, freeze, Rect.back, he]
  · intro e he
    have hz : Rect.center l h.val (0:Fin 2) = 0 := by simp [Rect.center]
    simp [Rect.view, freeze, hz, he, separate h hl s t hs ht e he]

theorem pin_physical (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) (h : ℕ+) (l : Rect.Size) (hl : (l timeAxis).val = 2*2*h.val)
    (s t : Finset (Rect.Edge l)) (hs : ∀ e ∈ s, Rect.atSlice h.val e)
    (ht : ∀ e ∈ t, Rect.atSlice h.val e) (z : Pair (Rect.Edge l) g.image) :
    pin μ (joint (wave (Rect.prior g l μ) (Rect.axisKernel μ β h l))) s t z =
      (∫ U, Real.exp (-β * Rect.wilsonEnergy (freeze h s t z U))
        ∂(Rect.prior g l μ)) / Rect.normalizer μ l β := by
  let ν := Rect.prior g l μ
  let K := Rect.axisKernel μ β h l
  let p := joint (wave ν K)
  let q (U : Rect.Configuration g l) :=
    Real.exp (-β * Rect.wilsonEnergy U) / Rect.normalizer μ l β
  have hp : Continuous p := ((Complex.continuous_re.comp K.continuous).div_const _).pow 2
  have hq : Continuous q :=
    (continuous_const.mul (Rect.continuous_energy g l)).rexp.div_const _
  let T (U : Rect.Configuration g l) :=
    (Rect.view h.val (1:Fin 2) U, Rect.view h.val (0:Fin 2) U)
  have hT : Continuous T :=
    (continuous_pi fun _ => continuous_apply _).prodMk
      (continuous_pi fun _ => continuous_apply _)
  rw [← integral_div]
  refine determine (law (Rect.Edge l) μ) ν (agrees s t) T (freeze h s t)
    hT (freeze_cont h s t) (freeze_mp μ h s t) ?_ (reads_freeze h hl s t hs ht)
    (pin_cont μ hp s t) hq (pin_agrees μ p s t) ?_ z
  · intro u u' hu U
    funext e
    unfold freeze
    split_ifs with h₁ h₂
    · exact hu.1 _ h₁
    · exact hu.2 _ h₂
    · rfl
  · intro f hf hfix
    refine (pin_test μ s t hp hf hfix).trans ?_
    simp only [q, div_mul_eq_mul_div, integral_div]
    refine (integral_prod (μ:=ν) (ν:=ν) _ (compact_int (hp.mul hf))).trans ?_
    refine physical_joint μ β h hl (A := fun x y => f (x,y)) hf ?_
    intro x x' y y' hx hy
    exact hfix _ _ ⟨fun e he => hx e (hs e he), fun e he => hy e (ht e he)⟩

end Slice
