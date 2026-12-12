import CutGeometry

/-!
A fixed finite stencil centered strictly inside the positive half of the time
circle eventually avoids all reflected positive links. The same mesh cutoff
works for every physical period and every admissible integer center.
-/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson Filter

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- Site at physical time n and spatial origin. -/
def tick (C : WilsonFamily g) (N p n : ℕ) : Site (C.period p * C.denominator N) :=
  Pi.single timeAxis ((↑(n * (C.denominator N).val)) : ZMod _)

private lemma stencil_coordinate {P d n : ℕ} (z : ℤ)
    (hd : 2 * z.natAbs + 2 ≤ d) (hn : 1 ≤ n) (hp : 2 * n < P) :
    let y := ((z : ZMod (P*d)) + ↑(n*d)).val
    0 < y ∧ 2 * (y + 1) ≤ P*d := by
  have hl : d ≤ n * d := by simpa using Nat.mul_le_mul_right d hn
  have hu : (2*n + 1) * d ≤ P*d := Nat.mul_le_mul_right d hp
  rw [Nat.add_mul, one_mul, Nat.mul_assoc] at hu
  let a := (z + (↑(n*d) : ℤ)).toNat
  have ha : 0 < a ∧ 2 * (a + 1) ≤ P*d := by unfold a; omega
  have hcast : (z : ZMod (P*d)) + ↑(n*d) = ↑a := by
    have he : (a : ℤ) = z + (↑(n*d) : ℤ) := Int.toNat_of_nonneg (by omega)
    rw [← Int.cast_natCast (R := ZMod (P*d)) a, he, Int.cast_add, Int.cast_natCast]
  dsimp only
  rw [hcast, ZMod.val_natCast_of_lt (by omega : a < P*d)]
  exact ha

private lemma mirror_outside {l : ℕ+} (x : Site l) (a : Axis)
    (hx : 0 < (x timeAxis).val ∧ 2 * ((x timeAxis).val + 1) ≤ l.val) :
    ¬ pos (mirror (x, a)) := by
  intro hh
  have hb := hh.2
  by_cases ha : a = timeAxis
  · subst a
    simp only [mirror, if_true, Pi.sub_apply, Pi.single_eq_same, timeMirror, shifted_val] at hb
    omega
  · have hne : x timeAxis ≠ 0 := by
      intro he
      simp [he] at hx
    simp only [mirror, ha, if_false, timeMirror, if_true, ZMod.neg_val, if_neg hne] at hb
    omega

theorem local_time (hr : WilsonRegularity C) (v : C.Token) :
    ∀ᶠ N : ℕ in atTop, ∀ (p n : ℕ), 1 ≤ n → 2*n < (C.period p).val →
      ∀ U V : Configuration g (C.period p * C.denominator N),
        (∀ e, ¬ pos (mirror e) → U e = V e) →
        C.insertion N p v (tick C N p n) U = C.insertion N p v (tick C N p n) V := by
  obtain ⟨stencil, hst⟩ := hr.localSupport v
  let r := stencil.sup (fun z => (z timeAxis).natAbs)
  filter_upwards [C.denominatorStrict.tendsto_atTop.eventually
    (eventually_ge_atTop (2 * r + 2))] with N hN
  intro p n hn hp U V he
  apply hst N p (tick C N p n) U V
  rintro ⟨x, a⟩ hx _
  obtain ⟨z, hz, hx'⟩ := Finset.mem_image.mp hx
  change _ = x at hx'
  subst x
  apply he
  apply mirror_outside
  simp only [Pi.add_apply, tick, Pi.single_eq_same]
  have hz' : (z timeAxis).natAbs ≤ r :=
    Finset.le_sup (f := fun z => (z timeAxis).natAbs) hz
  exact stencil_coordinate (z timeAxis) (by omega : 2 * (z timeAxis).natAbs + 2 ≤
    (C.denominator N).val) hn hp

end WilsonCut
