import CountContrastExpansion

/-! A spatial difference of two marking kernels is represented by
its two-point and four-point differences. Simultaneous spatial
translation preserves this representation. -/
noncomputable section
namespace Count
open Thermal WilsonStrip WilsonCut YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

private theorem first_four {H : ℕ} (h : 4 ≤ H) (f : Fin H → ℂ) :
    (∏ i : Fin H, if i.val < 4 then f i else 1) =
      ∏ i : Fin 4, f (Fin.castLE h i) := by
  rw [← Finset.prod_filter]
  symm
  refine Finset.prod_bij (fun i _ => Fin.castLE h i) ?_ ?_ ?_ (fun i _ => rfl)
  · exact fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
  · exact fun _ _ _ _ he => Fin.ext (congrArg (fun k : Fin H => k.val) he)
  · intro i hi
    exact ⟨⟨i.val,(Finset.mem_filter.mp hi).2⟩,Finset.mem_univ _,rfl⟩

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

theorem four_contrast (L : WilsonData B C) (v : C.Token) :
    ∀ᶠ N in atTop, ∀ p H, (C.period p).val = 2*H → 4 ≤ H →
      ∀ b c : Site (C.period p * C.denominator N), b timeAxis = 0 → c timeAxis = 0 →
      loop (law C N p) id (fourWord (WilsonStrip.empty C N p)
        (contrast C L.regular v N p b c) H) =
        Z C N p H * fourthDiff C v N p b c := by
  let _ := C.probability
  let _ := C.invariantHaar
  filter_upwards [site_insert L v] with N hi p H hp hH b c hb hc
  let _ : NeZero H := ⟨by omega⟩
  let d := (C.denominator N).val
  have hd : 0 < d := (C.denominator N).property
  have hl : (C.period p * C.denominator N).val = 2*H*d := by rw [PNat.mul_coe,hp]
  have hin := hi p H (by omega) hl
  rw [contrast, shifted_eq L v N p b hb, shifted_eq L v N p c hc, strip_sub]
  dsimp only [Z,WilsonStrip.empty]
  rw [four_rotate _ _ _ _ hH, partition_eq C.haar d hd hl (by omega) (C.beta N p),
    ← productDiff_integral L.regular v N p b c]
  let F := siteMark C L.regular v N p b - siteMark C L.regular v N p c
  refine evaluate C.haar d hd hl (by omega) (C.beta N p)
    (fun i => if i.val < 4 then F else 1) (productDiff C v N p b c)
    (productDiff_cont L.regular v N p b c) ?_
  intro z
  let f (i : Fin H) := F (z.2.1 i,z.2.2.1 i,z.2.2.2 i)
  refine Eq.trans ?_ ((first_four hH f).trans ?_)
  · refine Finset.prod_congr rfl fun i _ => ?_
    split <;> rfl
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold f F
  rw [ContinuousMap.sub_apply, ← hin b hb z, ← hin c hc z]
  rfl

theorem contrast_represents (L : WilsonData B C) {v : C.Token}
    (hv : WilsonPair.Reflected C v) :
    ∀ᶠ N in atTop, ∀ p H, (C.period p).val = 2*H → 4 ≤ H →
      ∀ b c : Site (C.period p * C.denominator N), b timeAxis = 0 → c timeAxis = 0 →
      Represents (law C N p) (WilsonStrip.empty C N p) (contrast C L.regular v N p b c) H
        (pairDiff C v N p b c b c) (fourthDiff C v N p b c) := by
  filter_upwards [shifted_represents L hv, mixed_contrast L v, four_contrast L v]
    with N hr hm hf p H hp hH b c hb hc
  have h₁ := hr p H hp hH b hb
  have h₂ := hr p H hp hH c hc
  refine ⟨h₁.positive,?_,?_,hf p H hp hH b c hb hc⟩
  · intro x y
    simp only [contrast,ContinuousMap.sub_apply,star_sub,h₁.symmetric x y,h₂.symmetric x y]
  · intro j hj hjH
    exact hm p H hp hH b c b c hb hc hb hc j hj hjH

theorem translated_represents (L : WilsonData B C) {v : C.Token}
    (hv : WilsonPair.Reflected C v) :
    ∀ᶠ N in atTop, ∀ p H, (C.period p).val = 2*H → 4 ≤ H →
      ∀ b c u : Site (C.period p * C.denominator N),
      b timeAxis = 0 → c timeAxis = 0 → u timeAxis = 0 →
      Represents (law C N p) (WilsonStrip.empty C N p)
        (contrast C L.regular v N p (b+u) (c+u)) H
        (pairDiff C v N p b c b c) (fourthDiff C v N p b c) := by
  let _ := C.probability
  filter_upwards [contrast_represents L hv] with N hr p H hp hH b c u hb hc hu
  rw [contrast_pull]
  exact represent_pull (law C N p) (shift u) (shift_cont g u) (shift_mp C.haar u)
    (empty_shift C N p u hu) (hr p H hp hH b c hb hc)

end Count
