import RectDensity

/-! A single strip has two fixed spatial sections. Only the interior
links on its two halves are sampled independently. -/
noncomputable section
namespace Count
open YangMills (GaugeGroup Axis timeAxis)
open Rect MeasureTheory Thermal
open scoped WilsonCut Classical

variable {l : Rect.Size} {g : GaugeGroup} {d : ℕ}

private theorem one_weight (hd : 0 < d) (hl : (l timeAxis).val = 2*d) (e : Edge l) :
    weight d e + weight d (mirror e) = 1 := by
  obtain ⟨x,a⟩ := e
  have hx := (x timeAxis).val_lt
  by_cases ha : a = timeAxis
  · subst a
    simp only [weight, active, mirror, if_true, Pi.sub_apply, Pi.single_eq_same,
      timeMirror, shifted_val, ne_eq, not_true_eq_false, and_false, false_and, or_false, if_false]
    split_ifs <;> first | omega | norm_num
  by_cases hz : x timeAxis = 0
  · simp [weight,active,mirror,ha,timeMirror,hz,hd]
    norm_num
  have hp := mt (ZMod.val_eq_zero _).mp hz
  simp only [weight, active, mirror, ha, if_false, if_true, timeMirror,
    ZMod.neg_val, hz, ne_eq, not_false_eq_true, and_true, true_and]
  split_ifs <;> first | omega | norm_num

private theorem one_energy (hd : 0 < d) (hl : (l timeAxis).val = 2*d) (U : Configuration g l) :
    wilsonEnergy U = energy d U + energy d (timeMirrorLinks U) := by
  rw [energy_reflect, energy, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← add_mul,one_weight hd hl,one_mul]
  rfl

private def choose (d : ℕ) (e : Edge l) : Fin 4 × Fin 1 × Edge l :=
  if pos e then (3,0,e) else if pos (mirror e) then (2,0,mirror e)
  else if atSlice d e then (0,0,e) else (1,0,e)

private theorem choose_inj (d : ℕ) : Function.Injective (choose (l:=l) d) := by
  let undo (s : Fin 4 × Fin 1 × Edge l) := if s.1 = 2 then mirror s.2.2 else s.2.2
  suffices Function.LeftInverse undo (choose d) from this.injective
  intro e
  unfold choose
  split_ifs <;> simp [undo,show mirror (mirror e) = e from mirror_involutive l e]

private def closeOne (d : ℕ) (z : Samples g l 1) (e : Edge l) : g.image :=
  let s := choose d e
  orient s.1 e (Thermal.get z s.1 s.2.1 s.2.2)

private theorem close_mp (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (d : ℕ) :
    MeasurePreserving (closeOne (g:=g) d) (arraysLaw (Fin 1) (prior g l μ)) (prior g l μ) := by
  apply paste_mp μ (choose d) (choose_inj d) (fun e => orient (choose d e).1 e)
  intro e
  unfold orient
  split
  · have h : MeasurePreserving (Inv.inv ∘ Prod.fst) (μ.prod μ) μ :=
      measurePreserving_snd.comp (measurePreserving_mul_prod_inv μ μ)
    have hm := h.map_eq
    rw [← Measure.map_map measurable_inv measurable_fst,
      (measurePreserving_fst (μ := μ) (ν := μ)).map_eq] at hm
    exact ⟨measurable_inv,hm⟩
  exact MeasurePreserving.id μ

private theorem halves_one (hd : 0 < d) (hl : (l timeAxis).val = 2*d) (z : Samples g l 1)
    (e : Edge l) (he : active d e) :
    closeOne d z e = part d (z.2.1 0) (z.1 0) (z.2.2.2 0) e ∧
    timeMirrorLinks (closeOne d z) e = part d (z.2.1 0) (z.1 0) (z.2.2.1 0) e := by
  have ev : Even (l timeAxis).val := hl ▸ even_two.mul_right _
  have hh : (l timeAxis).val / 2 = d := by omega
  by_cases hp : pos e
  · have hz : ¬atSlice 0 e := fun h => (zero_slice h).1 hp
    have hx : ¬atSlice d e := fun h => by have := hp.2; rw [hh,h.1] at this; omega
    have hn := disjoint ev e hp
    have hi := mirror_involutive l e
    have hr : closeOne d z (mirror e) = timeMirrorLinks (z.2.2.1 0) (mirror e) := by
      rw [mirror_time]
      simp [closeOne,choose,hn,hi,hp,orient,Thermal.get]
    rw [mirror_eq_of hr,mirrorLinks_involutive g l]
    simp [closeOne,choose,hp,orient,Thermal.get,part,hz,hx]
  have hn : ¬pos (mirror e) := by
    obtain ⟨x,a⟩ := e
    by_cases ha : a = timeAxis
    · subst a
      rw [neg_time_iff ev,hh]
      exact not_le_of_gt (he.resolve_right (by simp))
    rw [neg_space_iff ev x ha,hh]
    exact not_lt_of_ge (he.elim le_of_lt fun h => h.1.le)
  rw [fixed ev _ _ hp hn]
  have hc : atSlice 0 e ∨ atSlice d e := by
    rcases he with h|h
    · have ht : (e.1 timeAxis).val < (l timeAxis).val / 2 := h.trans_eq hh.symm
      have hx : ¬(0 < (e.1 timeAxis).val ∨ e.2 = timeAxis) := fun hx => hp ⟨hx,ht⟩
      exact .inl ⟨Nat.eq_zero_of_not_pos (fun hh => hx (.inl hh)),fun ha => hx (.inr ha)⟩
    exact .inr h
  rcases hc with hz|hx
  · have hx : ¬atSlice d e := fun h => hd.ne (hz.1.symm.trans h.1)
    simp [closeOne,choose,hp,hn,orient,Thermal.get,part,hz,hx]
  have hz : ¬atSlice 0 e := fun h => hd.ne (h.1.symm.trans hx.1)
  simp [closeOne,choose,hp,hn,orient,Thermal.get,part,hz,hx]

private theorem one_factor (hd : 0 < d) (hl : (l timeAxis).val = 2*d) (β : ℝ) (z : Samples g l 1) :
    (∏ i : Fin 1, localFactor (boltz g l d β) 1 (z.1 i) (z.1 (i+1))
      (z.2.1 i) (z.2.2.1 i) (z.2.2.2 i)) =
    (Real.exp (-β * wilsonEnergy (closeOne d z)) : ℂ) := by
  have he : (0:Fin 1) + 1 = 0 := by decide
  have hdl : d < (l timeAxis).val := by omega
  rw [Fin.prod_univ_one,he,one_energy hd hl]
  simp only [localFactor, boltz_star, ContinuousMap.one_apply, mul_one]
  rw [energy_eq d hdl _ _ (fun e h => (halves_one hd hl z e h).1),
    energy_eq d hdl _ _ (fun e h => (halves_one hd hl z e h).2),
    mul_add, Real.exp_add, Complex.ofReal_mul, mul_comm]
  rfl

theorem partition_one (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (hd : 0 < d) (hl : (l timeAxis).val = 2*d) (β : ℝ) :
    partition (prior g l μ) (strip (prior g l μ) (boltz g l d β) 1) 1 =
      normalizer μ l β := by
  rw [partition, empty_list, loop_integral (prior g l μ) (boltz g l d β) _ (by simp)
    (fun _ : Fin 1 => 1) (by intro i; simp)]
  simp_rw [one_factor hd hl β]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  have hc : Continuous (fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)) :=
    (continuous_const.mul (continuous_energy g l)).rexp
  have hm := close_mp (l:=l) μ d
  have hi := integral_map (μ := arraysLaw (Fin 1) (prior g l μ))
    hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi.symm

end Count
