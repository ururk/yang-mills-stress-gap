import SliceSeparated
import SliceFrozen
import SliceResponse
import SliceEnumeration
import SlicePath

/-! A discrete mixed difference of pinned free energies is attained by
a covariance in an interpolation of two changes to the fixed links. -/
noncomputable section
namespace Slice
open MeasureTheory
open YangMills (GaugeGroup)
open scoped WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
    (β : ℝ) (h : ℕ+) (i : Fin 4)

abbrev Edges (h : ℕ+) (i : Fin 4) := Rect.Edge (shape h i)
abbrev Values (g : GaugeGroup) (h : ℕ+) (i : Fin 4) := Pair (Edges h i) g.image

def change (a b : Finset (Edges h i)) (z u : Values g h i) (s t : ℝ) :=
  let H := pinned h a b z
  let F := pinned h a b (z.1,u.2)
  let G := pinned h a b (u.1,z.2)
  Seam.mixed (prior μ h i) (fun x => Real.exp (-β * H x))
    (fun x => β*(H x - F x)) (fun x => β*(H x - G x)) s t

def difference (a b : Finset (Edges h i)) (z u : Values g h i) :=
  let f := pin μ (joint (amplitude μ β h i)) a b
  Real.log (f z) + Real.log (f u) - Real.log (f (z.1,u.2)) - Real.log (f (u.1,z.2))

variable [μ.IsHaarMeasure]

theorem log_pin {a b : Finset (Edges h i)} (ha : a ⊆ boundary h i) (hb : b ⊆ boundary h i)
    (z : Values g h i) :
    Real.log (pin μ (joint (amplitude μ β h i)) a b z) =
      free (prior μ h i) β (pinned h a b z) - Real.log (Rect.normalizer μ (shape h i) β) := by
  have he := pin_physical μ β h _ (shape_time h i) a b
    (fun e he => (mem_boundary h i e).mp (ha he))
    (fun e he => (mem_boundary h i e).mp (hb he)) z
  have hp : 0 < pin μ (joint (amplitude μ β h i)) a b z :=
    pin_pos μ (joint_cont (state μ β h i)) (joint_pos (state μ β h i)) a b z
  have hn := Rect.positive μ β (shape h i)
  unfold amplitude prior kernel at hp ⊢
  rw [he] at hp ⊢
  exact Real.log_div ((div_pos_iff_of_pos_right hn).mp hp).ne' hn.ne'

theorem attained {a b : Finset (Edges h i)} (ha : a ⊆ boundary h i) (hb : b ⊆ boundary h i)
    (z u : Values g h i) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ t ∈ Set.Ioo (0:ℝ) 1,
      difference μ β h i a b z u = change μ β h i a b z u s t := by
  have he := separated h (shape_time h i) a b
    (fun e he => (mem_boundary h i e).mp (ha he))
    (fun e he => (mem_boundary h i e).mp (hb he)) z u
  obtain ⟨s,hs,t,ht,hv⟩ := response (prior μ h i) β
    (pinned_cont h a b z) (pinned_cont h a b (z.1,u.2)) (pinned_cont h a b (u.1,z.2)) he
  refine ⟨s,hs,t,ht,?_⟩
  simp only [difference, log_pin μ β h i ha hb]
  unfold change
  linarith only [hv]

end Slice
