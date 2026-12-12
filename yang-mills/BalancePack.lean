import SlicePhysical
import SlicePressure
import MirrorBase
import MirrorHaar

/-! The translates of one opposite-slice pair partition the time coordinates.
Resampling the links of each pair therefore factors its prior integral. -/

noncomputable section
namespace Balance
open MeasureTheory Slice
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut Classical

private theorem pull_integral {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {R : X → Y} (h : MeasurePreserving R μ ν) {F : Y → ℝ} (hf : Continuous F) :
    (∫ y, F y ∂ν) = ∫ x, F (R x) ∂μ := by
  conv_lhs => rw [← h.map_eq]
  exact integral_map h.measurable.aemeasurable hf.aestronglyMeasurable

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]

private theorem disjoint_product {l : Rect.Size} {J : Type}
    (F : J → Rect.Configuration g l → ℝ) (P : J → Rect.Edge l → Prop)
    (hc : ∀ j, Continuous (F j))
    (hd : ∀ j k e, P j e → P k e → j = k)
    (hl : ∀ j U V, (∀ e, P j e → U e = V e) → F j U = F j V)
    (hn : ∀ j, (∫ U, F j U ∂ Rect.prior g l μ) = 1) (s : Finset J) :
    (∫ U, ∏ j ∈ s, F j U ∂ Rect.prior g l μ) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let G (U : Rect.Configuration g l) := ∏ k ∈ s, F k U
    have hg : Continuous G := continuous_finsetProd _ fun k _ => hc k
    have hgs (U V : Rect.Configuration g l) : G (WilsonCut.splice (P j) U V) = G U := by
      refine Finset.prod_congr rfl fun k hk => hl k _ _ fun e he => ?_
      have hne : ¬P j e := fun hh => hj ((hd k j e he hh) ▸ hk)
      simp only [WilsonCut.splice,if_neg hne]
    have hfs (U V : Rect.Configuration g l) : F j (WilsonCut.splice (P j) U V) = F j V :=
      hl j _ _ fun e he => by simp only [WilsonCut.splice,if_pos he]
    simp only [Finset.prod_insert hj]
    change (∫ U, F j U * G U ∂ Rect.prior g l μ) = 1
    refine (pull_integral (F := fun U => F j U * G U)
      (WilsonCut.resample μ (P j)) ((hc j).mul hg)).trans ?_
    simp only [hgs,hfs]
    have hprod := integral_prod_mul (μ := Rect.prior g l μ) (ν := Rect.prior g l μ) G (F j)
    rw [hn j,show (∫ U, G U ∂ Rect.prior g l μ) = 1 from ih,one_mul] at hprod
    exact (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)).trans hprod

variable (h : ℕ+) (i : Fin 4)

private def hit (j : Fin (2*h.val)) (k : Fin 2) : ℕ := 2*k.val*h.val+j.val

private theorem hit_inj {j j' : Fin (2*h.val)} {k k' : Fin 2}
    (he : hit h j k = hit h j' k') : j = j' ∧ k = k' := by
  fin_cases k <;> fin_cases k' <;> norm_num [hit] at he ⊢ <;> omega

private def clock (e : Rect.Edge (shape h i)) : ℕ :=
  (e.1 timeAxis - (h.val : ZMod (shape h i timeAxis).val)).val

private def source (j : Fin (2*h.val)) (k : Fin 2) (e : Rect.Edge (shape h i)) :
    Rect.Edge (shape h i) :=
  (e.1 + Rect.center (shape h i) h.val k + Mirror.offset (shape h i) (j.val + 2),e.2)

private theorem clock_source (j : Fin (2*h.val)) (k : Fin 2)
    (e : Rect.Edge (shape h i)) (he : Rect.atSlice h.val e) :
    clock h i (source h i j k e) = hit h j k := by
  have ht : e.1 timeAxis = (h.val : ZMod (shape h i timeAxis).val) := by
    rw [← he.1, ZMod.natCast_zmod_val]
  have hb : hit h j k < (shape h i timeAxis).val := by
    rw [shape_time]
    fin_cases k <;> norm_num [hit] <;> omega
  unfold clock
  refine Eq.trans ?_ (ZMod.val_natCast_of_lt hb)
  congr 1
  simp only [source,Pi.add_apply,Rect.center,Mirror.offset,Pi.single_eq_same,
    Nat.add_sub_cancel,ht,hit,Nat.cast_add]
  abel

theorem pack {A : Rect.Configuration g (shape h i) → Rect.Configuration g (shape h i) → ℝ}
    (ha : Continuous (Function.uncurry A))
    (hloc : ∀ x x' y y', (∀ e, Rect.atSlice h.val e → x e = x' e) →
      (∀ e, Rect.atSlice h.val e → y e = y' e) → A x y = A x' y')
    (hn : (∫ z, Function.uncurry A z ∂(prior μ h i).prod (prior μ h i)) = 1) :
    (∫ U, ∏ j : Fin (2*h.val),
      A (Rect.view h.val (1 : Fin 2) (Mirror.shift (Mirror.offset (shape h i) (j.val + 2)) U))
        (Rect.view h.val (0 : Fin 2) (Mirror.shift (Mirror.offset (shape h i) (j.val + 2)) U))
      ∂prior μ h i) = 1 := by
  let V (j : Fin (2*h.val)) (k : Fin 2) (U : Rect.Configuration g (shape h i)) :=
    fun e => U (source h i j k e)
  let F (j : Fin (2*h.val)) (U : Rect.Configuration g (shape h i)) := A (V j 1 U) (V j 0 U)
  let P (j : Fin (2*h.val)) (e : Rect.Edge (shape h i)) :=
    ∃ k : Fin 2, clock h i e = hit h j k
  have hv (j) (k) : Continuous (V j k) := continuous_pi fun e => continuous_apply _
  have hc (j) : Continuous (F j) := ha.comp ((hv j 1).prodMk (hv j 0))
  have hm (j) (k) : MeasurePreserving (V j k) (prior μ h i) (prior μ h i) :=
    (Mirror.translate_mp μ (Rect.center (shape h i) h.val k)).comp
      (Mirror.translate_mp μ (Mirror.offset (shape h i) (j.val + 2)))
  refine disjoint_product μ F P hc ?_ ?_ ?_ Finset.univ
  · rintro j j' e ⟨k,hk⟩ ⟨k',hk'⟩
    exact (hit_inj h (hk.symm.trans hk')).1
  · intro j U W he
    exact hloc _ _ _ _ (fun e hl => he _ ⟨1,clock_source h i j 1 e hl⟩)
      (fun e hl => he _ ⟨0,clock_source h i j 0 e hl⟩)
  · intro j
    let Q (e : Rect.Edge (shape h i)) := clock h i e = hit h j 0
    rw [pull_integral (WilsonCut.resample μ Q) (hc j)]
    refine Eq.trans ?_ ((pull_integral ((hm j 1).prod (hm j 0)) ha).symm.trans hn)
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change A (V j 1 (WilsonCut.splice Q z.1 z.2)) (V j 0 (WilsonCut.splice Q z.1 z.2)) =
      A (V j 1 z.1) (V j 0 z.2)
    apply hloc
    · intro e he
      have hh : ¬ Q (source h i j 1 e) := by
        intro hh
        exact one_ne_zero (hit_inj h ((clock_source h i j 1 e he).symm.trans hh)).2
      simp only [V,WilsonCut.splice,if_neg hh]
    · intro e he
      have hh : Q (source h i j 0 e) := clock_source h i j 0 e he
      simp only [V,WilsonCut.splice,if_pos hh]

end Balance
