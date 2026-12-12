import CutBinomial

/-! A single Hausdorff moment sequence satisfies the finite binomial bounds
at every order but fails the fractional-loss test. This is a scalar example.
We make no claim that it arises from the Wilson lattice measure. -/

noncomputable section
namespace WilsonCut.Obstruction
open Filter
open scoped Topology

/-- Uniform measure on [0,1] has spectral parameters arbitrarily close to one. -/
def slow (t : ℕ) : ℝ := 1 / ((t : ℝ) + 1)

theorem slow_moment (t : ℕ) : slow t = ∫ x : ℝ in (0:ℝ)..1, x^t := by
  simp [slow, integral_pow]

private def d (k : ℕ) : ℕ → ℝ :=
  Nat.rec slow (fun _ f t => f t - f (t+2)) k

private lemma step (k t : ℕ) : d (k+1) t = d k t - d k (t+2) := rfl

private lemma expand (r t : ℕ) : tower slow r t = d (2*r) t := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [tower_succ, show 2*(r+1) = 2*r+1+1 by omega, delta, ih, ih, ih]
    rfl

private lemma shift (k t : ℕ) :
    d k (t+2) = d k t * ((t : ℝ)+1) / ((t : ℝ)+3+2*k) := by
  induction k generalizing t with
  | zero =>
    change slow (t+2) = slow t * _ / _
    unfold slow
    push_cast
    field_simp
    ring
  | succ k ih =>
    rw [step k (t+2), step k t, ih (t+2), ih t]
    push_cast
    field_simp
    ring

private def factor (k t : ℕ) : ℝ := 2 * ((k : ℝ)+1) / ((t : ℝ)+3+2*k)

private lemma next (k t : ℕ) : d (k+1) t = d k t * factor k t := by
  rw [step, shift, factor]
  field_simp
  ring

private lemma d_pos (k t : ℕ) : 0 < d k t := by
  induction k with
  | zero => change 0 < slow t; unfold slow; positivity
  | succ k ih =>
    rw [next]
    exact mul_pos ih (by unfold factor; positivity)

theorem tower_pos (r t : ℕ) : 0 < tower slow r t := by
  rw [expand]
  exact d_pos _ _

theorem tower_decreases (r t : ℕ) : tower slow r (t+2) < tower slow r t := by
  rw [expand, expand]
  exact sub_pos.mp (show 0 < d (2*r+1) t from d_pos _ _)

/-- Every order, every finite window and every allowed starting index. -/
theorem all_orders (r n a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) :
    (Nat.choose (n-a+2*r) (2*r) : ℝ) * tower slow r (2*n) ≤ slow (2*a) := by
  refine binomial_tail slow r n (ha.trans han) (fun j _ i _ _ => (tower_pos j _).le)
    (fun j _ i _ _ => ?_) a ha han
  rw [show 2*(i+1) = 2*i+2 by omega]
  exact (tower_decreases j _).le

theorem window (r n : ℕ) (hn : 1 ≤ n) :
    (Nat.choose (n-1+2*r) (2*r) : ℝ) * tower slow r (2*n) ≤ slow 2 :=
  all_orders r n 1 le_rfl hn

private lemma small_factor (k : ℕ) : Tendsto (factor k) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℕ => (t : ℝ)+3+2*k) atTop atTop :=
    tendsto_atTop_mono (f := fun t : ℕ => (t : ℝ))
      (fun t => by linarith [Nat.cast_nonneg (α := ℝ) k]) tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop ht

/-- At each fixed order the ratio between consecutive even samples tends to one. -/
theorem ratio_limit (r : ℕ) :
    Tendsto (fun t => tower slow r (t+2) / tower slow r t) atTop (𝓝 1) := by
  have h := (small_factor (2*r)).const_sub (1:ℝ)
  rw [sub_zero] at h
  apply h.congr
  intro t
  rw [expand, expand, eq_div_iff (d_pos _ _).ne']
  have e := next (2*r) t
  rw [step] at e
  linarith only [e]

private lemma relative (r t : ℕ) :
    tower slow (r+1) t / tower slow r t = factor (2*r) t * factor (2*r+1) t := by
  rw [expand, expand, show 2*(r+1) = 2*r+1+1 by omega, next, next,
    div_eq_iff (d_pos _ _).ne']
  ring

theorem relative_limit (r : ℕ) :
    Tendsto (fun t => tower slow (r+1) t / tower slow r t) atTop (𝓝 0) := by
  simp_rw [relative]
  simpa only [zero_mul] using (small_factor (2*r)).mul (small_factor (2*r+1))

/-- The precise fractional-loss statistic of the first two orders. -/
theorem exact_fraction (t : ℕ) :
    delta (delta slow) t / delta slow t = 48 / (((t : ℝ)+7) * ((t : ℝ)+9)) := by
  change tower slow (1+1) t / tower slow 1 t = _
  rw [relative]
  unfold factor
  push_cast
  field_simp
  ring

theorem no_fraction {q : ℝ} (hq : q < 1) :
    ¬ ∃ᶠ n : ℕ in atTop, (1-q) * delta slow (2*n) ≤ delta (delta slow) (2*n) := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by change n ≤ 2*n; omega) tendsto_id
  have h := ((relative_limit 1).comp ht).eventually (gt_mem_nhds (sub_pos.mpr hq))
  intro hf
  obtain ⟨n, hn, hl⟩ := (hf.and_eventually h).exists
  exact ((div_lt_iff₀ (tower_pos 1 (2*n))).mp hl).not_ge hn

end WilsonCut.Obstruction
