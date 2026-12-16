import CountPull
import ThermalWilson

/-! Spatial translation on a Wilson strip preserves the unmarked
kernel and translates only the site of the central insertion. -/
noncomputable section
namespace Count
open Thermal WilsonStrip YangMills YangMills.Wilson WilsonCut MeasureTheory Filter
open scoped Classical WilsonCut

section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

private theorem three (f : X × X × X → ℂ) (hf : Continuous f) :
    (∫ z, f z ∂μ.prod (μ.prod μ)) = ∫ t, ∫ a, ∫ b, f (t,a,b) ∂μ ∂μ ∂μ := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  rw [integral_prod f (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with t
  exact integral_prod (μ := μ) (ν := μ) (fun p => f (t,p))
    ((hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem strip_shift {R : X → X} (hr : Continuous R) (hp : MeasurePreserving R μ μ)
    (w F G : Triple X) (hw : ∀ t x a, w (R t,R x,R a) = w (t,x,a))
    (hf : ∀ t a b, F (R t,R a,R b) = G (t,a,b)) (x y : X) :
    strip μ w F (R x,R y) = strip μ w G (x,y) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let f := fun z : X × X × X =>
    star (w (z.1,R x,z.2.1)) * w (z.1,R y,z.2.2) * F z
  have hc : Continuous f := by unfold f; fun_prop
  have hm := hp.prod (hp.prod hp)
  have hi := integral_map (μ := μ.prod (μ.prod μ)) hm.measurable.aemeasurable
    hc.aestronglyMeasurable
  rw [hm.map_eq, three μ f hc,
    three μ (fun z => f (Prod.map R (Prod.map R R) z))
      (hc.comp (hr.prodMap (hr.prodMap hr)))] at hi
  simp only [f, Prod.map_apply, hw, hf] at hi
  exact hi

end

variable {g : GaugeGroup} {l : ℕ+}

def shift (b : Site l) (U : Configuration g l) : Configuration g l :=
  fun e => U (e.1+b,e.2)

theorem shift_cont (g : GaugeGroup) (b : Site l) :
    Continuous (shift (g:=g) b) :=
  continuous_pi fun _ => continuous_apply _

theorem shift_mp (μ : Measure g.image) [IsProbabilityMeasure μ] (b : Site l) :
    MeasurePreserving (shift b) (prior g l μ) (prior g l μ) :=
  translate_mp μ b

theorem energy_shift (d : ℕ) (b : Site l) (hb : b timeAxis = 0) (U : Configuration g l) :
    energy d (shift b U) = energy d U := by
  unfold energy
  refine Fintype.sum_equiv ((Equiv.addRight b).prodCongr (Equiv.refl Directions)) _ _ ?_
  rintro ⟨x,a⟩
  change weight d (x,a.val.2) * face (fun e => U (e.1+b,e.2)) (x,a) =
    weight d (x+b,a.val.2) * face U (x+b,a)
  rw [face_translate]
  simp [weight,active,hb]

theorem boltz_shift (d : ℕ) (β : ℝ) (b : Site l) (hb : b timeAxis = 0)
    (t x a : Configuration g l) :
    boltz g l d β (shift b t,shift b x,shift b a) = boltz g l d β (t,x,a) := by
  have he : part d (shift b t) (shift b x) (shift b a) = shift b (part d t x a) := by
    funext e
    have hm (n : ℕ) : atSlice n (e.1+b,e.2) ↔ atSlice n e := by
      simp only [atSlice,Pi.add_apply,hb,add_zero]
    unfold shift part
    by_cases hz : atSlice 0 e
    · rw [if_pos hz, if_pos ((hm 0).mpr hz)]
    rw [if_neg hz, if_neg (mt (hm 0).mp hz)]
    by_cases hd : atSlice d e
    · rw [if_pos hd, if_pos ((hm d).mpr hd)]
    rw [if_neg hd, if_neg (mt (hm d).mp hd)]
  simp only [boltz,ContinuousMap.coe_mk,he,energy_shift d b hb]

theorem empty_shift (C : WilsonFamily g) (N p : ℕ) (b : Site (C.period p * C.denominator N))
    (hb : b timeAxis = 0) (x y : Configuration g (C.period p * C.denominator N)) :
    WilsonStrip.empty C N p (shift b x,shift b y) = WilsonStrip.empty C N p (x,y) := by
  let _ := C.probability
  exact strip_shift (law C N p) (shift_cont g b) (shift_mp C.haar b)
    (halfWeight C N p) 1 1 (boltz_shift _ _ _ hb) (by intros; rfl) x y

def shifted (C : WilsonFamily g) (hr : WilsonRegularity C) (v : C.Token)
    (N p : ℕ) (b : Site (C.period p * C.denominator N)) :=
  pull (shift b) (shift_cont g b) (marked C hr v N p)

variable {C : WilsonFamily g} {B : Maxwell.Reference g}

theorem stitch_shift (b : Site l) (hb : b timeAxis = 0) (t x y : Configuration g l) :
    stitch (shift b t) (shift b x) (shift b y) = shift b (stitch t x y) := by
  funext e
  obtain ⟨z,a⟩ := e
  have hm : timeMirror (z+b) = timeMirror z + b := by
    funext i
    by_cases hi : i = timeAxis <;> simp [timeMirror,hi,hb]
  have hp : pos (z+b,a) ↔ pos (z,a) := by simp [pos,hb]
  have hq : pos (mirror (z+b,a)) ↔ pos (mirror (z,a)) := by
    by_cases ha : a = timeAxis <;> simp [pos,mirror,ha,hm,hb]
  have ht : timeMirrorLinks (shift b x) (z,a) = timeMirrorLinks x (z+b,a) := by
    simp only [timeMirrorLinks,shift,hm,add_sub_right_comm (timeMirror z) b]
  change (if pos (z,a) then y (z+b,a) else if pos (mirror (z,a)) then
      timeMirrorLinks (shift b x) (z,a) else t (z+b,a)) =
    (if pos (z+b,a) then y (z+b,a) else if pos (mirror (z+b,a)) then
      timeMirrorLinks x (z+b,a) else t (z+b,a))
  rw [ht]
  by_cases ha : pos (z,a)
  · rw [if_pos ha,if_pos (hp.mpr ha)]
  rw [if_neg ha,if_neg (mt hp.mp ha)]
  by_cases ha' : pos (mirror (z,a))
  · rw [if_pos ha',if_pos (hq.mpr ha')]
  rw [if_neg ha',if_neg (mt hq.mp ha')]

def siteMark (C : WilsonFamily g) (hr : WilsonRegularity C) (v : C.Token)
    (N p : ℕ) (b : Site (C.period p * C.denominator N)) :
    Triple (Configuration g (C.period p * C.denominator N)) :=
  ⟨fun z => C.insertion N p v b (stitch z.1 z.2.1 z.2.2),
    (hr.continuous N p v b).comp (stitch_cont _ _)⟩

theorem shifted_eq (L : WilsonData B C) (v : C.Token) (N p : ℕ)
    (b : Site (C.period p * C.denominator N)) (hb : b timeAxis = 0) :
    let _ := C.probability
    shifted C L.regular v N p b =
      strip (law C N p) (halfWeight C N p) (siteMark C L.regular v N p b) := by
  let _ := C.probability
  ext ⟨x,y⟩ : 1
  refine strip_shift (law C N p) (shift_cont g b) (shift_mp C.haar b) (halfWeight C N p)
    (mark C L.regular v N p) (siteMark C L.regular v N p b)
    (boltz_shift _ _ _ hb) ?_ x y
  intro t u w
  change C.insertion N p v 0 (stitch (shift b t) (shift b u) (shift b w)) =
    C.insertion N p v b (stitch t u w)
  rw [stitch_shift b hb]
  have h := L.translate N p v 0 b (stitch t u w)
  rw [zero_add] at h
  exact h.symm

theorem shifted_represents (L : WilsonData B C) {v : C.Token} (hv : WilsonPair.Reflected C v) :
    ∀ᶠ N : ℕ in atTop, ∀ p H : ℕ, (C.period p).val = 2*H → 4 ≤ H →
      ∀ b : Site (C.period p * C.denominator N), b timeAxis = 0 →
        Represents (law C N p) (WilsonStrip.empty C N p) (shifted C L.regular v N p b) H
          (fun j => corr C v N p (2*j)) (four C v N p) := by
  let _ := C.probability
  filter_upwards [represents L hv] with N hN p H hp hH b hb
  exact represent_pull (law C N p) (shift b) (shift_cont g b) (shift_mp C.haar b)
    (empty_shift C N p b hb) (hN p H hp hH)

end Count
