import CountPressure
import ClusterPower

/-! At positive lengths the log trace excess over a finite reference pressure
is nonnegative up to the reference length, and bounded by the log purity loss. -/
noncomputable section
namespace Count
open Filter Thermal WilsonStrip YangMills
open scoped WilsonCut

variable {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ) {H t : ℕ}

def excess (H t : ℕ) : ℝ :=
  Real.log (Z C N p t) - (t:ℝ) / H * Real.log (Z C N p H)

theorem excess_nonneg (ht : 0 < t) (hle : t ≤ H) : 0 ≤ excess C N p H t := by
  let _ := C.probability
  have hp : Positive (empty C N p) := strip_pos (law C N p) (halfWeight C N p)
  have hh : 0 < H := ht.trans_le hle
  have ha := axis_mono (law C N p) hp ht hle
    (positive_partition C N p t ht) (positive_partition C N p H hh)
  unfold excess Z
  rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hh), mul_comm]
  exact ha

private theorem finite_growth {ι : Type} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hH : 0 < H) (t k : ℕ) :
    (∑ i, x i ^ (t+k))^H ≤ (∑ i, x i ^ t)^H * (∑ i, x i ^ H)^k := by
  rcases isEmpty_or_nonempty ι with he|he
  · simp [zero_pow hH.ne']
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hm : x j ^ H ≤ ∑ i, x i ^ H :=
    Finset.single_le_sum (f := fun i => x i ^ H) (fun i _ => pow_nonneg (hx i) H)
      (Finset.mem_univ j)
  have hb : (∑ i, x i ^ (t+k)) ≤ (∑ i, x i ^ t) * x j ^ k := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hx i) (hj i hi) _) (pow_nonneg (hx i) _)
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _) hb H).trans ?_
  rw [mul_pow, ← pow_mul, Nat.mul_comm k H, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (hx j) H) hm k)
    (pow_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) t) H)

theorem excess_add (hH : 0 < H) (ht : 0 < t) (k : ℕ) :
    excess C N p H (t+k) ≤ excess C N p H t := by
  let _ := C.probability
  have hp : Positive (empty C N p) := strip_pos (law C N p) (halfWeight C N p)
  obtain ⟨G,a,ha,hs⟩ := Cluster.power_limit (law C N p) hp
  have hb : (Z C N p (t+k))^H ≤ (Z C N p t)^H * (Z C N p H)^k :=
    le_of_tendsto_of_tendsto ((hs (t+k) (by omega)).pow H)
      (((hs t ht).pow H).mul ((hs H hH).pow k))
      (Eventually.of_forall fun i => finite_growth (a i) (ha i) hH t k)
  have hz : 0 < Z C N p t := positive_partition C N p t ht
  have hd : 0 < Z C N p (t+k) := positive_partition C N p _ (by omega)
  have hy : 0 < Z C N p H := positive_partition C N p H hH
  have he := Real.log_le_log (pow_pos hd H) hb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at he
  unfold excess
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hH : (0:ℝ) < H)
  simp only [sub_mul, mul_right_comm (_ / _),div_mul_cancel₀ _ (by positivity : (H:ℝ) ≠ 0), Nat.cast_add, add_mul]
  linarith only [he]

theorem excess_le_ratio (hH : 0 < H) (ht : 0 < t) :
    excess C N p H t ≤ 2 * Real.log (Z C N p t) - Real.log (Z C N p (2*t)) := by
  have hu := excess_add C N p hH ht t
  rw [← two_mul] at hu
  unfold excess at hu ⊢
  push_cast at hu
  rw [mul_div_assoc, mul_assoc] at hu
  linarith only [hu]

theorem short_iff_log (hH : 0 < H) (ht : 0 < t) (α : ℝ) :
    (Z C N p t)^2 < (H:ℝ)^α * Z C N p (2*t) ↔
    2 * Real.log (Z C N p t) - Real.log (Z C N p (2*t)) < α * Real.log H := by
  have hz : 0 < Z C N p t := positive_partition C N p t ht
  have hd : 0 < Z C N p (2*t) := positive_partition C N p _ (by omega)
  have hh : (0:ℝ) < H := Nat.cast_pos.mpr hH
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) hd.ne', Real.log_rpow hh]
  push_cast
  exact sub_lt_iff_lt_add.symm

end Count
