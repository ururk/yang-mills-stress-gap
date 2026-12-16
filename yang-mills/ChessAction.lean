import ChessBase

/-! Each cell contains all plaquettes based at its lower corner.
Over the entire torus the cell sum is sixteen times the action. -/
noncomputable section
namespace Chess
open YangMills (Axis GaugeGroup Directions timeAxis)
open MeasureTheory
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

theorem cell_cont (g : GaugeGroup) (x : Rect.Site l) :
    Continuous (cell (g:=g) x) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    Seam.observable_cont g _

theorem bill_cont (g : GaugeGroup) (s : Pattern l) : Continuous (bill (g:=g) s) := by
  refine continuous_finsetSum _ fun x _ => ?_
  split
  · exact cell_cont _ _
  · exact continuous_const

theorem cell_nonneg (x : Rect.Site l) (U : Rect.Configuration g l) : 0 ≤ cell x U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Mirror.face_nonneg _ _

theorem anchor (x : Rect.Site l) (U : Rect.Configuration g l) :
    (∑ d : Directions, Seam.observable (x,d) U) ≤ cell x U := by
  let b : Bits := fun _ => false
  refine Finset.sum_le_sum fun d _ => ?_
  have hz : corner l d b = 0 := by funext a; simp [corner,b]
  have h := Finset.single_le_sum
    (f:=fun c : Bits => Seam.observable (x + corner l d c,d) U)
    (fun _ _ => Mirror.face_nonneg _ _) (Finset.mem_univ b)
  rwa [hz,add_zero] at h

theorem face_le (x : Rect.Site l) (d : Directions) (U : Rect.Configuration g l) :
    Seam.observable (x,d) U ≤ cell x U :=
  (Finset.single_le_sum (f:=fun a : Directions => Seam.observable (x,a) U)
      (fun _ _ => Mirror.face_nonneg _ _) (Finset.mem_univ d)).trans (anchor x U)

theorem total (U : Rect.Configuration g l) :
    bill (fun _ => true) U = 16 * Rect.wilsonEnergy U := by
  have ht (d : Directions) (b : Bits) :
      (∑ x : Rect.Site l, Seam.observable (x + corner l d b,d) U) =
        ∑ x : Rect.Site l, Seam.observable (x,d) U :=
    Equiv.sum_comp (Equiv.addRight (corner l d b)) (fun x => Seam.observable (x,d) U)
  have hn : Fintype.card Bits = 16 := by simp [Bits,Axis]
  have he : Rect.wilsonEnergy U = ∑ d : Directions, ∑ x : Rect.Site l,
      Seam.observable (x,d) U := by
    rw [Rect.wilsonEnergy,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  simp only [bill, if_true, cell, he]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  simp only [ht,Finset.sum_const,Finset.card_univ,hn,nsmul_eq_mul,Nat.cast_ofNat]

theorem shift_count (v : Rect.Site l) (s : Pattern l) : count (shift v s) = count s :=
  Equiv.sum_comp (Equiv.addRight v) (fun x => if s x then (1:ℝ) else 0)

theorem shift_bill (v : Rect.Site l) (s : Pattern l) (U : Rect.Configuration g l) :
    bill (shift v s) (Mirror.shift v U) = bill s U := by
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun x => ?_
  change (if s (x+v) then cell x (Mirror.shift v U) else 0) =
    if s (x+v) then cell (x+v) U else 0
  split
  · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
    rw [add_right_comm x v (corner l d b)]
    exact Rect.face_translate U (x + corner l d b) v d
  · rfl

theorem shift_energy (v : Rect.Site l) (U : Rect.Configuration g l) :
    Rect.wilsonEnergy (Mirror.shift v U) = Rect.wilsonEnergy U := by
  unfold Rect.wilsonEnergy
  refine Fintype.sum_equiv ((Equiv.addRight v).prodCongr (Equiv.refl Directions)) _ _ ?_
  rintro ⟨x,a⟩
  exact Rect.face_translate U x v a

variable (μ : Measure g.image) [IsProbabilityMeasure μ] (β t : ℝ)

theorem tilted_pos (s : Pattern l) : 0 < tilted μ β t s :=
  Slice.definite _ ((Seam.base_cont g l β).mul (continuous_const.mul (bill_cont g s)).rexp)
    (fun _ => mul_pos (Real.exp_pos _) (Real.exp_pos _))

theorem tilted_shift (v : Rect.Site l) (s : Pattern l) :
    tilted μ β t (shift v s) = tilted μ β t s := by
  have hm : MeasurePreserving (Mirror.shift v) (Rect.prior g l μ) (Rect.prior g l μ) :=
    Mirror.translate_mp μ v
  have hc : Continuous (fun U : Rect.Configuration g l =>
      Real.exp (-β * Rect.wilsonEnergy U) * Real.exp (t * bill (shift v s) U)) :=
    (Seam.base_cont g l β).mul (continuous_const.mul (bill_cont g (shift v s))).rexp
  have he := integral_map (μ:=Rect.prior g l μ) hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at he
  simp only [shift_bill, shift_energy] at he
  exact he

omit [IsProbabilityMeasure μ] in
theorem empty (l : Rect.Size) :
    tilted μ β t (l:=l) (fun _ => false) = Rect.normalizer μ l β := by
  simp [tilted, bill, Rect.normalizer]

theorem all (l : Rect.Size) :
    tilted μ β (β / 16) (l:=l) (fun _ => true) = 1 := by
  have h (U : Rect.Configuration g l) :
      Real.exp (-β * Rect.wilsonEnergy U) * Real.exp (β/16 * bill (fun _ => true) U) = 1 := by
    rw [total,← Real.exp_add,show -β * Rect.wilsonEnergy U +
      β/16 * (16 * Rect.wilsonEnergy U) = 0 by ring,Real.exp_zero]
  simp only [tilted,h, integral_const, probReal_univ, one_smul]

end Chess
