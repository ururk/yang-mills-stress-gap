import SliceChange
import SliceTarget

/-! A sufficient estimate on two changes of pinned Wilson links.
The order of observations may depend on the box. -/
noncomputable section
namespace Slice
open MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut

abbrev Listing (h : ℕ+) (i : Fin 4) := Fin (boundary h i).card ≃ ↥(boundary h i)
abbrev path {h : ℕ+} {i : Fin 4} (e : Listing h i) := enumerate (boundary h i) e

variable {g : GaugeGroup} (μ : Measure g.image) (β : ℝ) (h : ℕ+) (i : Fin 4)

def Weak (A B : Reveal (boundary h i)) (d : ℕ → ℕ → ℝ) : Prop :=
  ∀ j < A.count, ∀ k < B.count, ∀ z w : Values g h i,
    ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) 1,
    |change μ β h i (A.seen (j+1)) (B.seen (k+1)) z
      (mix (A.seen j) (B.seen k) z w) s t| ≤ d j k

def LocalTest : Prop :=
  ∀ i : Fin 4, ∃ e f : Listing h i,
    Weak μ β h i (path e) (path f) (fun _ _ => 1/(250*((boundary h i).card:ℝ)))

variable [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem weak_controlled (A B : Reveal (boundary h i)) {d : ℕ → ℕ → ℝ}
    (hw : Weak μ β h i A B d) :
    Controlled μ (joint (amplitude μ β h i)) A B d := by
  intro j hj k hk z w
  obtain ⟨s,hs,t,ht,he⟩ := attained μ β h i (within A (Nat.succ_le_of_lt hj))
    (within B (Nat.succ_le_of_lt hk)) z (mix (A.seen j) (B.seen k) z w)
  change |difference μ β h i _ _ z _| ≤ d j k
  rw [he]
  exact hw j hj k hk z w s hs t ht

theorem information_le_bill (A B : Reveal (boundary h i)) :
    information μ β h i ≤ bill μ (joint (amplitude μ β h i)) A B := by
  apply info_cap μ A B (state μ β h i)
  intro x x' y y' hx hy
  exact wave_local μ β h (fun e he => hx e ((mem_boundary h i e).mpr he))
    (fun e he => hy e ((mem_boundary h i e).mpr he))

theorem sum_square (A B : Reveal (boundary h i)) {d : ℕ → ℕ → ℝ}
    (hw : Weak μ β h i A B d) :
    information μ β h i ≤ 2 * ∑ j ∈ Finset.range A.count,
      ∑ k ∈ Finset.range B.count, (d j k)^2 := by
  have hv := state μ β h i
  exact (information_le_bill μ β h i A B).trans
    (bill_cap μ A B (joint_cont hv) (joint_pos hv) (joint_norm hv)
      (weak_controlled μ β h i A B hw))

theorem uniform_info (e f : Listing h i)
    (hw : Weak μ β h i (path e) (path f) (fun _ _ => 1/(250*((boundary h i).card:ℝ)))) :
    information μ β h i ≤ 1/30000 := by
  have hv := state μ β h i
  exact (information_le_bill μ β h i (path e) (path f)).trans
    (uniform_cap μ (path e) (path f) (joint_cont hv) (joint_pos hv) (joint_norm hv)
      (n := (boundary h i).card) rfl rfl (weak_controlled μ β h i _ _ hw))

theorem local_test (ht : LocalTest μ β h) : Physical.drop μ β (2*h.val) ≤ 1/1000 := by
  apply info_test μ β h
  intro j
  obtain ⟨e,f,hw⟩ := ht j
  exact uniform_info μ β h j e f hw

theorem strong_pair (hx : 1/1000 < Physical.drop μ β (2*h.val)) :
    ∃ i : Fin 4, ∀ e f : Listing h i,
      ¬ Weak μ β h i (path e) (path f) (fun _ _ => 1/(250*((boundary h i).card:ℝ))) := by
  obtain ⟨j,hj⟩ := info_witness μ β h hx
  exact ⟨j,fun e f hw => hj.not_ge (uniform_info μ β h j e f hw)⟩

end Slice
