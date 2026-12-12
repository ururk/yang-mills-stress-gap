import OrbitBase

/-! Prescribed gauges on the two sections extend independently to the
whole torus. The first section is stored in coordinates shifted by 2h. -/
noncomputable section
namespace Orbit
open YangMills (GaugeGroup timeAxis)
open Slice
open scoped WilsonCut Classical

variable {l : Rect.Size} {X : Type} [Group X]

def move (σ τ : Rect.Site l → X) (z : Pair (Rect.Edge l) X) :=
  (act σ z.1,act τ z.2)

theorem tip_time (e : Rect.Edge l) (he : e.2 ≠ timeAxis) :
    tip e timeAxis = e.1 timeAxis := by
  simp [tip,he]

theorem shifted_tip (h : ℕ+) (e : Rect.Edge l) :
    tip (Rect.back h.val (1 : Fin 2) e) =
      tip e - Rect.center l h.val (1 : Fin 2) := by
  simp only [tip,Rect.back]
  abel

def extend (h : ℕ+) (σ τ : Rect.Site l → X) (x : Rect.Site l) :=
  if (x timeAxis).val = h.val then τ x else σ (x - Rect.center l h.val (1 : Fin 2))

variable (h : ℕ+) (i : Fin 4)

theorem freeze_move {g : GaugeGroup} (σ τ : Rect.Site (shape h i) → g.image)
    (s t : Finset (Edges h i)) (hs : s ⊆ boundary h i) (ht : t ⊆ boundary h i)
    (z : Values g h i) (U : Rect.Configuration g (shape h i)) :
    freeze h s t (move σ τ z) (act (extend h σ τ) U) =
      act (extend h σ τ) (freeze h s t z U) := by
  funext e
  by_cases he : Rect.back h.val (1 : Fin 2) e ∈ s
  · have he' := (mem_boundary h i _).mp (hs he)
    have hsp : e.2 ≠ timeAxis := he'.2
    have hfar : (e.1 timeAxis).val ≠ h.val := by
      intro hv
      apply separate h (shape_time h i) s (boundary h i)
        (fun d hd => (mem_boundary h i d).mp (hs hd))
        (fun d hd => (mem_boundary h i d).mp hd) e
        ((mem_boundary h i e).mpr ⟨hv,hsp⟩) he
    simp only [freeze, he, if_true, move, act, extend, tip_time e hsp, hfar,
      if_false, shifted_tip]
    rfl
  · by_cases he' : e ∈ t
    · have ht' := (mem_boundary h i _).mp (ht he')
      simp only [freeze, he, if_false, he', if_true, move, act, extend, tip_time e ht'.2, ht'.1]
    · simp only [act,freeze,he,he',if_false]

end Orbit
