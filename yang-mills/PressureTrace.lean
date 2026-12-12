import ThermalConvex

/-! A positive transfer gives monotone pressure along one axis and a
quadratic bound on the trace defect after doubling that axis. -/

noncomputable section
namespace Thermal
open MeasureTheory Filter
open scoped Topology ComplexOrder

section Finite

variable {ι : Type} [Fintype ι]

private theorem power_mono (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) :
    (∑ i, x i ^ m)^n ≤ (∑ i, x i ^ n)^m := by
  rcases isEmpty_or_nonempty ι with he|he
  · simp [zero_pow hn.ne', zero_pow (hn.trans_le h).ne']
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hs : 0 ≤ ∑ i, x i ^ n := Finset.sum_nonneg fun i _ => pow_nonneg (hx i) n
  have hm : x j ^ n ≤ ∑ i, x i ^ n :=
    Finset.single_le_sum (f := fun i => x i ^ n) (fun i _ => pow_nonneg (hx i) n)
      (Finset.mem_univ j)
  have hb : (∑ i, x i ^ m) ≤ (∑ i, x i ^ n) * x j ^ (m-n) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    calc
      _ = x i ^ n * x i ^ (m-n) := by rw [← pow_add, Nat.add_sub_of_le h]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hx i) (hj i hi) _) (pow_nonneg (hx i) _)
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) m) hb n).trans ?_
  rw [mul_pow, ← pow_mul, Nat.mul_comm (m-n) n, pow_mul]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (hx j) n) hm (m-n)) (pow_nonneg hs n)).trans_eq
      (by rw [← pow_add, Nat.add_sub_of_le h])

private theorem power_triple (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    (∑ i, x i ^ (n*3)) ≤ (∑ i, x i ^ n) * (∑ i, x i ^ (n*2)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [show n*3 = n + n*2 by omega, pow_add]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun j => x j ^ (n*2)) (fun j _ => pow_nonneg (hx j) _) hi) (pow_nonneg (hx i) _)

variable [DecidableEq ι]

private def off (x : ι → ℝ) (p : ι × ι) : ℝ :=
  if p.1 = p.2 then 0 else x p.1 * x p.2

private theorem off_sum (x : ι → ℝ) :
    (∑ p, off x p) = (∑ i, x i)^2 - ∑ i, (x i)^2 := by
  rw [eq_sub_iff_add_eq, Fintype.sum_prod_type, ← Finset.sum_add_distrib, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  have hd : (x i)^2 = ∑ j, if i = j then (x i)^2 else 0 := by simp
  rw [hd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [off, h, sq]

/-- Each nonzero ordered pair has a second, transposed copy of equal mass.
This gains the factor two in the quadratic estimate. -/
private theorem off_square (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    2 * ((∑ i, (x i)^2)^2 - ∑ i, ((x i)^2)^2) ≤
      ((∑ i, x i)^2 - ∑ i, (x i)^2)^2 := by
  have ho (p : ι × ι) : 0 ≤ off x p := by
    unfold off
    split
    · exact le_rfl
    exact mul_nonneg (hx _) (hx _)
  have hpair (p : ι × ι) : 2 * off x p ≤ ∑ q, off x q := by
    obtain ⟨i,j⟩ := p
    by_cases h : i = j
    · rw [show off x (i,j) = 0 by simp [off,h], mul_zero]
      exact Finset.sum_nonneg fun q _ => ho q
    have hn : (i,j) ≠ (j,i) := fun h' => h (congrArg Prod.fst h')
    calc
      _ = ∑ p ∈ ({(i,j),(j,i)} : Finset (ι × ι)), off x p := by
        simp [off, hn, h, Ne.symm h, mul_comm (x j), two_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun q _ _ => ho q)
  rw [← off_sum (fun i => (x i)^2), ← off_sum x, Finset.mul_sum, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  have he : off (fun i => (x i)^2) p = off x p ^ 2 := by
    unfold off
    split <;> simp [mul_pow]
  rw [he, sq, ← mul_assoc, mul_comm (off x p) (∑ q, off x q)]
  exact mul_le_mul_of_nonneg_right (hpair p) (ho p)

end Finite

private theorem scalar_square {z y u : ℝ} (hz : 0 < z) (hy : 0 < y) (hu : 0 < u)
    (hm : y ≤ z^2) (hs : 2 * Real.log z - Real.log y ≤ 1/10)
    (hd : 2 * (y^2-u) ≤ (z^2-y)^2) :
    2 * Real.log y - Real.log u ≤ (2 * Real.log z - Real.log y)^2 := by
  let d := 2 * Real.log z - Real.log y
  change d ≤ 1/10 at hs
  have hlow : 1-d ≤ y / z^2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < y / z^2 by positivity)
    rw [Real.log_div hy.ne' (by positivity), Real.log_pow] at h
    norm_num at h
    unfold d
    linarith
  have hlin : 9/10 * (z^2-y) ≤ d*y := by
    have h := (le_div_iff₀ (by positivity : 0 < z^2)).mp hlow
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hm)]
  have hsq : 4 * (y^2-u) ≤ 3 * d^2 * y^2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr hm)) hlin 2
    nlinarith [sq_nonneg (z^2-y)]
  have hd0 : 0 ≤ d := by
    have h := (div_le_one (by positivity : 0 < z^2)).mpr hm
    linarith
  have hbig : 3 * y^2 ≤ 4 * u := by
    have h := pow_le_pow_left₀ hd0 hs 2
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg y)]
  have hlast : y^2 / u ≤ 1 + d^2 := by
    rw [div_le_iff₀ hu]
    nlinarith [mul_le_mul_of_nonneg_left hbig (sq_nonneg d)]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < y^2 / u by positivity)
  rw [Real.log_div (by positivity) hu.ne', Real.log_pow] at hlog
  norm_num at hlog
  change 2 * Real.log y - Real.log u ≤ d^2
  linarith

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- A common sequence of finite spectra for all the powers of the transfer. -/
private theorem power_limit {K : Kernel X} (hK : Positive K) :
    ∃ (G : ℕ → Grid X) (a : ∀ k, (G k).ι → ℝ),
      (∀ k i, 0 ≤ a k i) ∧
      ∀ n : ℕ, 0 < n → Tendsto (fun k => ∑ i, a k i ^ n) atTop (𝓝 (partition μ K n)) := by
  obtain ⟨G, hG⟩ := grids X
  have hl := loop_limit μ (fun k => (G k).approx) (fun k => (G k).approx_measurable) hG
  refine ⟨G, fun k => ((G k).pos μ hK).isHermitian.eigenvalues,
    fun k => ((G k).pos μ hK).eigenvalues_nonneg, fun n hn => ?_⟩
  refine (hl (emptyWord K n)).congr' (Eventually.of_forall fun k => ?_)
  rw [(G k).empty_eq μ K n hn]
  let M := (G k).transfer μ K
  let hM := (G k).pos μ hK
  let V := star hM.isHermitian.eigenvectorUnitary
  let D := Unitary.conjStarAlgAut ℂ (Matrix (G k).ι (G k).ι ℂ) V
  have diagM : D M = diag hM.isHermitian.eigenvalues :=
    hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have transport : Matrix.trace (M^n) = Matrix.trace (D (M^n)) := by
    unfold D
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  change (Matrix.trace (M^n)).re = _
  rw [transport, map_pow, diagM]
  simpa only [Nat.mul_one, pow_one] using trace_plain hM.isHermitian.eigenvalues n 1

theorem axis_mono {K : Kernel X} (hK : Positive K) {n m : ℕ}
    (hn : 0 < n) (h : n ≤ m) (hz : 0 < partition μ K n) (hy : 0 < partition μ K m) :
    Real.log (partition μ K m) * n ≤ Real.log (partition μ K n) * m := by
  obtain ⟨G, a, ha, ht⟩ := power_limit μ hK
  have hb := le_of_tendsto_of_tendsto ((ht m (hn.trans_le h)).pow n) ((ht n hn).pow m)
    (Eventually.of_forall fun k => power_mono (a k) (ha k) hn h)
  have he := (Real.log_le_log_iff (pow_pos hy n) (pow_pos hz m)).mpr hb
  rw [Real.log_pow, Real.log_pow] at he
  rwa [mul_comm, mul_comm (Real.log (partition μ K n))]

theorem axis_triple {K : Kernel X} (hK : Positive K) {n : ℕ} (hn : 0 < n) :
    partition μ K (n*3) ≤ partition μ K n * partition μ K (n*2) := by
  obtain ⟨G, a, ha, ht⟩ := power_limit μ hK
  exact le_of_tendsto_of_tendsto (ht (n*3) (by omega)) ((ht n hn).mul (ht (n*2) (by omega)))
    (Eventually.of_forall fun k => power_triple (a k) (ha k) n)

theorem axis_square {K : Kernel X} (hK : Positive K) {n : ℕ} (hn : 0 < n)
    (hz : 0 < partition μ K n) (hy : 0 < partition μ K (2*n))
    (hu : 0 < partition μ K (4*n))
    (hs : 2 * Real.log (partition μ K n) - Real.log (partition μ K (2*n)) ≤ 1/10) :
    2 * Real.log (partition μ K (2*n)) - Real.log (partition μ K (4*n)) ≤
      (2 * Real.log (partition μ K n) - Real.log (partition μ K (2*n)))^2 := by
  have hm : partition μ K (2*n) ≤ partition μ K n ^ 2 := by
    apply (Real.log_le_log_iff hy (pow_pos hz 2)).mp
    rw [Real.log_pow]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n : ℝ))
    have h := axis_mono μ hK hn (by omega : n ≤ 2*n) hz hy
    push_cast at h ⊢
    linarith
  apply scalar_square hz hy hu hm hs
  obtain ⟨G, a, ha, ht⟩ := power_limit μ hK
  have z := ht n hn
  have y := ht (2*n) (by omega)
  have u := ht (4*n) (by omega)
  apply le_of_tendsto_of_tendsto (((y.pow 2).sub u).const_mul 2) (((z.pow 2).sub y).pow 2)
  refine Eventually.of_forall fun k => ?_
  have h := off_square (fun i => a k i ^ n) (fun i => pow_nonneg (ha k i) _)
  simpa only [← pow_mul, show n*2*2 = 4*n by omega, show n*2 = 2*n by omega,
    show 2*n*2 = 4*n by omega] using h

end Thermal
