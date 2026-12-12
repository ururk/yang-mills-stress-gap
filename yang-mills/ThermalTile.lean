import ThermalOwner
import ThermalUnity

/-! Translate both halves of every strip into the common lattice frame. -/

noncomputable section
namespace WilsonStrip
open WilsonCut YangMills YangMills.Wilson

variable {g : GaugeGroup} {l : ℕ+} {H : ℕ} [NeZero H]

def view (d : ℕ) (i : Fin H) (U : Configuration g l) : Configuration g l :=
  fun e => U (e.1 + center l d i, e.2)

omit [NeZero H] in
private theorem translated (d : ℕ) (i : Fin H) (U : Configuration g l) :
    energy d (view d i U) + energy d (timeMirrorLinks (view d i U)) =
      ∑ p : Site l × Directions, (weight d (back d i (p.1,p.2.val.2)) +
        weight d (mirror (back d i (p.1,p.2.val.2)))) * face U p := by
  rw [energy_reflect, energy, ← Finset.sum_add_distrib]
  refine Fintype.sum_equiv
    ((Equiv.addRight (center l d i)).prodCongr (Equiv.refl Directions)) _ _ ?_
  rintro ⟨x,a⟩
  have hf : face (view d i U) (x,a) = face U (x + center l d i,a) :=
    face_translate U x (center l d i) a
  simp [back, hf, add_mul]

theorem tiled (d : ℕ) (hd : 0 < d) (hl : l.val = 2*H*d) (hH : 2 ≤ H)
    (U : Configuration g l) :
    (∑ i : Fin H, (energy d (view d i U) + energy d (timeMirrorLinks (view d i U)))) =
      wilsonEnergy U := by
  simp_rw [translated]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul, unity d hd hl hH, one_mul]
  rfl

end WilsonStrip
