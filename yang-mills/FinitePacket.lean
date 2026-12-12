import Mathlib

/-! A deterministic sequence of finite linear combinations detects every
continuous linear operator acting nontrivially on at least one coefficient. -/

noncomputable section
namespace Probe

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def finitePacket (f : ℕ → E) (n : ℕ) : E :=
  ∑ j ∈ Finset.range n, ((Real.exp (-(n : ℝ) * j) : ℝ) : ℂ) • f j

/-- Isolate the first surviving coefficient. All later weights together cost at
most a factor of n exp(-n) relative to its weight. -/
theorem eventual_lower (f : ℕ → E) (hf : ∀ n, ‖f n‖ ≤ 1)
    (P : E →L[ℂ] E) (hp : ∃ j, P (f j) ≠ 0) :
    ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.exp (-(n : ℝ) * k) ≤ ‖P (finitePacket f n)‖ := by
  classical
  let k := Nat.find hp
  have hk : P (f k) ≠ 0 := Nat.find_spec hp
  have hc : 0 < ‖P (f k)‖ / 2 := half_pos (norm_pos_iff.mpr hk)
  refine ⟨k, ‖P (f k)‖ / 2, hc, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ)) * ‖P‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, pow_one, zero_mul] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_natCast_atTop_atTop).mul_const ‖P‖)
  filter_upwards [eventually_gt_atTop k, ht.eventually (gt_mem_nhds hc)] with n hn hsmall
  let w (j : ℕ) := Real.exp (-(n : ℝ) * j)
  let u (j : ℕ) := (w j : ℂ) • P (f j)
  let s := (Finset.range n).erase k
  have hw (j : ℕ) : 0 < w j := Real.exp_pos _
  have hu (j : ℕ) : ‖u j‖ = w j * ‖P (f j)‖ := by
    rw [show u j = (w j : ℂ) • P (f j) by rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hw j).le]
  have htail (j : ℕ) (hj : j ∈ s) :
      ‖u j‖ ≤ w k * Real.exp (-(n : ℝ)) * ‖P‖ := by
    rw [hu]
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
    · have hz : P (f j) = 0 := not_ne_iff.mp (Nat.find_min hp hlt)
      rw [hz, norm_zero, mul_zero]
      exact mul_nonneg (mul_pos (hw k) (Real.exp_pos _)).le (norm_nonneg _)
    · have hjk : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
      have hle : w j ≤ w k * Real.exp (-(n : ℝ)) := by
        unfold w
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left hjk (Nat.cast_nonneg (α := ℝ) n)]
      exact mul_le_mul hle ((P.le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hf j))) (norm_nonneg _)
          (mul_pos (hw k) (Real.exp_pos _)).le
  have hsum : ‖∑ j ∈ s, u j‖ ≤ ‖P (f k)‖ / 2 * w k := by
    have hcard : s.card ≤ n := Finset.card_erase_le.trans (Finset.card_range n).le
    calc
      _ ≤ ∑ j ∈ s, ‖u j‖ := norm_sum_le _ _
      _ ≤ s.card • (w k * Real.exp (-(n : ℝ)) * ‖P‖) :=
        Finset.sum_le_card_nsmul _ _ _ htail
      _ ≤ (n : ℝ) * (w k * Real.exp (-(n : ℝ)) * ‖P‖) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
          (mul_nonneg (mul_pos (hw k) (Real.exp_pos _)).le (norm_nonneg _))
      _ = ((n : ℝ) * Real.exp (-(n : ℝ)) * ‖P‖) * w k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (hw k).le
  have heq : P (finitePacket f n) = u k + ∑ j ∈ s, u j := by
    unfold finitePacket
    simp only [map_sum, map_smul]
    exact (Finset.add_sum_erase (Finset.range n) u (Finset.mem_range.mpr hn)).symm
  rw [heq]
  refine le_trans ?_ (norm_sub_le_norm_add (u k) (∑ j ∈ s, u j))
  rw [hu]
  change ‖P (f k)‖ / 2 * w k ≤ _
  linarith only [hsum]

end Probe
end
