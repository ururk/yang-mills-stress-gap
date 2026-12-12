import ThermalRead
import ThermalFour

/-! A fixed insertion stencil fits strictly inside each centered strip once
the mesh is sufficiently fine. The cutoff is uniform over physical periods. -/

noncomputable section
namespace WilsonStrip
open WilsonCut YangMills YangMills.Wilson Thermal Filter

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

private lemma signed_inside {m d : ℕ} [NeZero m] (hm : d ≤ m) (u : ℤ)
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

theorem insert_eq (L : WilsonData B C) (v : C.Token) :
    ∀ᶠ N : ℕ in atTop, ∀ (p H : ℕ) [NeZero H] (_hH : 2 ≤ H)
      (hl : (C.period p * C.denominator N).val = 2*H*(C.denominator N).val)
      (z : Samples g (C.period p * C.denominator N) H) (i : Fin H),
      C.insertion N p v (tick C N p (2*i.val))
        (assemble (C.denominator N).val (C.denominator N).property hl z) =
      mark C L.regular v N p (z.2.1 i, z.2.2.1 i, z.2.2.2 i) := by
  obtain ⟨stencil, hst⟩ := L.regular.localSupport v
  let r := stencil.sup (fun u => (u timeAxis).natAbs)
  filter_upwards [C.denominatorStrict.tendsto_atTop.eventually
    (eventually_gt_atTop r)] with N hN
  intro p H _ hH hl z i
  have he := L.translate N p v 0 (tick C N p (2*i.val))
    (assemble (C.denominator N).val (C.denominator N).property hl z)
  rw [zero_add] at he
  refine he.trans (hst N p 0 _ (stitch (z.2.1 i) (z.2.2.1 i) (z.2.2.2 i)) ?_)
  rintro ⟨x,a⟩ hx _
  obtain ⟨u, hu, hx'⟩ := Finset.mem_image.mp hx
  change _ = x at hx'
  subst x
  apply inside (C.denominator N).property hl hH z i
  simp only [Pi.add_apply, Pi.zero_apply, add_zero]
  have hm : (C.denominator N).val ≤ (C.period p * C.denominator N).val := by
    rw [hl]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hu' : (u timeAxis).natAbs ≤ r :=
    Finset.le_sup (f := fun u => (u timeAxis).natAbs) hu
  exact signed_inside hm (u timeAxis) (hu'.trans_lt hN)

end WilsonStrip
