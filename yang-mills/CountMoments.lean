import CountPullWilson
import CountChecks
import ThermalPressure

/-! The two marks may have unrelated spatial offsets. Rotating the
mixed word places the first at time zero and the second at time 2j. -/
noncomputable section
namespace Count
open Thermal WilsonStrip WilsonCut YangMills YangMills.Wilson MeasureTheory Filter
open scoped Classical WilsonCut

theorem mixed_rotate {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (w F G : Triple X)
    (H j : ℕ) (hj : 1 ≤ j) (hjH : j < H) :
    loop μ id (mixedWord (strip μ w 1) (strip μ w F) (strip μ w G) H j) =
      loop μ id (List.ofFn fun i : Fin H =>
        strip μ w (if i.val = 0 then F else if i.val = j then G else 1)) := by
  unfold mixedWord
  rw [List.append_assoc, List.append_assoc, loop_append_comm]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_append, List.length_replicate, List.length_singleton,
      List.length_ofFn]
    omega
  intro i hi hi'
  simp only [List.getElem_append, List.getElem_singleton, List.getElem_replicate,
    List.getElem_ofFn, List.length_append, List.length_singleton, List.length_replicate]
  split_ifs <;> first | rfl | omega

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

def spatialMoment (C : WilsonFamily g) (v : C.Token) (N p : ℕ)
    (b b' : Site (C.period p * C.denominator N)) (j : ℕ) : ℝ :=
  (C.finiteMoment N p (fun _ : Fin 2 => v)
    (fun i => if i = 0 then b else b' + tick C N p (2*j))).re

-- The signed time-coordinate test used in ThermalInsertion.
private lemma near {m d : ℕ} [NeZero m] (hm : d ≤ m) (u : ℤ)
    (hu : u.natAbs < d) :
    (u : ZMod m).val < d ∨ m - d < (u : ZMod m).val := by
  have hv := ZMod.val_natCast_of_lt (hu.trans_le hm)
  by_cases h : 0 ≤ u
  · left
    have he : (u : ZMod m) = (u.natAbs : ZMod m) := by
      rw [← Int.cast_natCast, show (u.natAbs : ℤ) = u by omega]
    rw [he, hv]
    exact hu
  · right
    have he : (u : ZMod m) = -(u.natAbs : ZMod m) := by
      rw [← Int.cast_natCast, ← Int.cast_neg, show -(u.natAbs : ℤ) = u by omega]
    have hn : (u.natAbs : ZMod m) ≠ 0 := by
      intro hz
      rw [hz, ZMod.val_zero] at hv
      omega
    rw [he, ZMod.neg_val, if_neg hn, hv]
    omega

theorem site_insert (L : WilsonData B C) (v : C.Token) :
    ∀ᶠ N : ℕ in atTop, ∀ (p H : ℕ) [NeZero H] (_hH : 2 ≤ H)
      (hl : (C.period p * C.denominator N).val = 2*H*(C.denominator N).val)
      (b : Site (C.period p * C.denominator N)), b timeAxis = 0 →
      ∀ (z : Samples g (C.period p * C.denominator N) H) (i : Fin H),
      C.insertion N p v (b + tick C N p (2*i.val))
        (assemble (C.denominator N).val (C.denominator N).property hl z) =
      siteMark C L.regular v N p b (z.2.1 i, z.2.2.1 i, z.2.2.2 i) := by
  obtain ⟨stencil,hst⟩ := L.regular.localSupport v
  let r := stencil.sup (fun u => (u timeAxis).natAbs)
  filter_upwards [C.denominatorStrict.tendsto_atTop.eventually
    (eventually_gt_atTop r)] with N hN
  intro p H _ hH hl b hb z i
  have he := L.translate N p v b (tick C N p (2*i.val))
    (assemble (C.denominator N).val (C.denominator N).property hl z)
  refine he.trans (hst N p b _ (stitch (z.2.1 i) (z.2.2.1 i) (z.2.2.2 i)) ?_)
  rintro ⟨x,a⟩ hx _
  obtain ⟨u,hu,hx'⟩ := Finset.mem_image.mp hx
  change _ = x at hx'
  subst x
  apply inside (C.denominator N).property hl hH z i
  simp only [Pi.add_apply,hb,add_zero]
  have hm : (C.denominator N).val ≤ (C.period p * C.denominator N).val := by
    rw [hl]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hu' : (u timeAxis).natAbs ≤ r :=
    Finset.le_sup (f:=fun u => (u timeAxis).natAbs) hu
  exact near hm (u timeAxis) (hu'.trans_lt hN)

private theorem two {H j : ℕ} (f g : Fin H → ℂ) (hj : 1 ≤ j) (h : j < H) :
    (∏ i : Fin H, if i.val = 0 then f i else if i.val = j then g i else 1) =
      f ⟨0,by omega⟩ * g ⟨j,h⟩ := by
  let a : Fin H := ⟨0,by omega⟩
  let b : Fin H := ⟨j,h⟩
  have hab : a ≠ b := by
    intro he
    have h' : 0 = j := congrArg Fin.val he
    omega
  rw [← Finset.prod_subset (Finset.subset_univ {a,b}) (by
    intro i _ hi
    simp only [a,b,Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hi
    rw [if_neg hi.1, if_neg hi.2]), Finset.prod_pair hab]
  simp [a,b,show j ≠ 0 by omega]

theorem shifted_mixed (L : WilsonData B C) (v : C.Token) :
    ∀ᶠ N in atTop, ∀ p H, (C.period p).val = 2*H → 4 ≤ H →
      ∀ b b' : Site (C.period p * C.denominator N), b timeAxis = 0 → b' timeAxis = 0 →
      ∀ j, 1 ≤ j → j < H →
      loop (law C N p) id (mixedWord (WilsonStrip.empty C N p)
        (shifted C L.regular v N p b) (shifted C L.regular v N p b') H j) =
        Z C N p H * spatialMoment C v N p b b' j := by
  let _ := C.probability
  let _ := C.invariantHaar
  filter_upwards [site_insert L v] with N hi p H hp hH b b' hb hb' j hj hjH
  let _ : NeZero H := ⟨by omega⟩
  let d := (C.denominator N).val
  have hd : 0 < d := (C.denominator N).property
  have hl : (C.period p * C.denominator N).val = 2*H*d := by rw [PNat.mul_coe,hp]
  have hin := hi p H (by omega) hl
  rw [shifted_eq L v N p b hb, shifted_eq L v N p b' hb']
  dsimp only [Z,WilsonStrip.empty,spatialMoment,WilsonFamily.finiteMoment]
  rw [mixed_rotate _ _ _ _ _ _ hj hjH, partition_eq C.haar d hd hl (by omega) (C.beta N p)]
  let f (U : Configuration g (C.period p * C.denominator N)) :=
    ∏ i : Fin 2, C.insertion N p v (if i = 0 then b else b' + tick C N p (2*j)) U
  have hf : Continuous f := continuous_finsetProd _ fun _ _ => L.regular.continuous _ _ _ _
  refine evaluate C.haar d hd hl (by omega) (C.beta N p)
    (fun i => if i.val = 0 then siteMark C L.regular v N p b
      else if i.val = j then siteMark C L.regular v N p b' else 1) f hf ?_
  intro z
  let site (u : Site (C.period p * C.denominator N)) (i : Fin H) :=
    siteMark C L.regular v N p u (z.2.1 i,z.2.2.1 i,z.2.2.2 i)
  have ht : tick C N p 0 = 0 := by
    rw [tick, Nat.zero_mul, Nat.cast_zero, Pi.single_zero]
  refine Eq.trans ?_ ((two (site b) (site b') hj hjH).trans ?_)
  · refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  unfold f site
  rw [← hin b hb z, ← hin b' hb' z, Fin.prod_univ_two]
  simp [ht,d]

end Count
