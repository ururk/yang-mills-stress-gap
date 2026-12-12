import MirrorBase

namespace Mirror
open YangMills (GaugeGroup)

/-- The normalized real trace of each unitary plaquette has modulus at most one. -/
theorem face_range {g : GaugeGroup} {l : Rect.Size} (p : Seam.Face l)
    (U : Rect.Configuration g l) : |Seam.observable p U - 1| ≤ 1 := by
  let V := (Rect.plaquette U p.1 p.2.val.1 p.2.val.2).val
  have hd : 0 < ((g.n + 1 : ℕ) : ℝ) := by positivity
  change |1 - V.val.trace.re / ((g.n + 1 : ℕ) : ℝ) - 1| ≤ 1
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_div, abs_of_pos hd,
    div_le_iff₀ hd, one_mul]
  calc
    _ ≤ ‖V.val.trace‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖V.val i i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (g.n + 1), (1:ℝ) :=
      Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary V.property i i
    _ = _ := by simp

end Mirror
