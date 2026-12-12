import SliceFreeze

/-! The opposite spatial sections occur in different halves of the
rectangular Wilson energy. Changing one assignment in each half has
zero mixed difference before integrating the remaining links. -/
noncomputable section
namespace Slice
open YangMills (GaugeGroup timeAxis)
open Rect
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Size}

def pinned (h : ℕ+) (s t : Finset (Edge l)) (z : Pair (Edge l) g.image)
    (U : Configuration g l) : ℝ := wilsonEnergy (freeze h s t z U)

theorem pinned_cont (h : ℕ+) (s t : Finset (Edge l)) (z : Pair (Edge l) g.image) :
    Continuous (pinned h s t z) :=
  (continuous_energy g l).comp ((freeze_cont h s t).comp (continuous_const.prodMk continuous_id))

private theorem far (h : ℕ+) (hl : (l timeAxis).val = 2*2*h.val) (e : Edge l)
    (he : atSlice h.val (back h.val (1 : Fin 2) e)) :
    pos (mirror e) := by
  have hh := h.property
  have hEven : Even (l timeAxis).val := ⟨2*h.val, by omega⟩
  obtain ⟨x,a⟩ := e
  obtain ⟨ht,ha⟩ := he
  change a ≠ timeAxis at ha
  rw [neg_space_iff hEven x ha]
  simp only [back, center, Pi.sub_apply, Pi.single_eq_same,
    show (1 : Fin 2).val = 1 from rfl, mul_one] at ht
  have hx : x timeAxis - ((2*h.val : ℕ) : ZMod (l timeAxis).val) =
      (h.val : ZMod (l timeAxis).val) := by
    conv_rhs => rw [← ht, ZMod.natCast_zmod_val]
  have hx' : x timeAxis = ((3*h.val : ℕ) : ZMod (l timeAxis).val) := by
    rw [sub_eq_iff_eq_add.mp hx, ← Nat.cast_add, show h.val + 2*h.val = 3*h.val by ring]
  have hlt : 3*h.val < (l timeAxis).val := by
    rw [hl]
    exact Nat.mul_lt_mul_of_pos_right (by decide) hh
  rw [hx', ZMod.val_natCast_of_lt hlt, hl, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact Nat.mul_lt_mul_of_pos_right (by decide) hh

private theorem mirrored_eq (U V : Configuration g l) (e : Edge l)
    (he : U (mirror e) = V (mirror e)) : timeMirrorLinks U e = timeMirrorLinks V e := by
  by_cases ha : e.2 = timeAxis
  · simp only [mirror, if_pos ha] at he
    simp only [timeMirrorLinks, if_pos ha, he]
  simp only [mirror, if_neg ha] at he
  simp only [timeMirrorLinks, if_neg ha, he]

theorem separated (h : ℕ+) (hl : (l timeAxis).val = 2*2*h.val) (s t : Finset (Edge l))
    (hs : ∀ e ∈ s, atSlice h.val e) (ht : ∀ e ∈ t, atSlice h.val e)
    (z w : Pair (Edge l) g.image) (U : Configuration g l) :
    pinned h s t w U + pinned h s t z U =
      pinned h s t (z.1,w.2) U + pinned h s t (w.1,z.2) U := by
  have hh := h.property
  have hEven : Even (l timeAxis).val := ⟨2*h.val, by omega⟩
  let d := (l timeAxis).val / 2
  have hd : d < (l timeAxis).val := Nat.div_lt_self (l timeAxis).property (by decide)
  have h₁ (u v : Pair (Edge l) g.image) (hu : u.2 = v.2) :
      energy d (freeze h s t u U) = energy d (freeze h s t v U) := by
    refine energy_eq d hd _ _ fun e he => ?_
    have hn : back h.val (1 : Fin 2) e ∉ s :=
      fun hx => (Mirror.active_iff hEven e).mp he (far h hl e (hs _ hx))
    simp only [freeze, if_neg hn, hu]
  have h₂ (u v : Pair (Edge l) g.image) (hu : u.1 = v.1) :
      energy d (timeMirrorLinks (freeze h s t u U)) =
        energy d (timeMirrorLinks (freeze h s t v U)) := by
    refine energy_eq d hd _ _ fun e he => mirrored_eq _ _ e ?_
    have hn : mirror e ∉ t := by
      intro hx
      have hx' := (ht _ hx).1
      exact (Mirror.active_iff hEven e).mp he ⟨.inl (by omega), by omega⟩
    simp only [freeze, if_neg hn, hu]
  simp only [pinned, Mirror.split_energy hEven]
  rw [h₁ w (z.1,w.2) rfl, h₂ w (w.1,z.2) rfl,
    h₁ z (w.1,z.2) rfl, h₂ z (z.1,w.2) rfl]
  abel

end Slice
