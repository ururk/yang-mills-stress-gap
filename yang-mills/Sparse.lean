import StressCriterion

/-! The ordered-limit form of the Wilson estimate (W).
Physical time is j+1. The additive slack in the finite prefactor lets us
use the two convergences successively for each individual separation. -/

noncomputable section
namespace WilsonPair
open YangMills Filter
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {o : ℕ → ℕ} {v : C.Token}

def Sparse (T : Hierarchy C) (m K : ℝ) : Prop :=
  ∃ᶠ j : ℕ in atTop, (diff (sample T none (density T)) j).re ≤
    K * Real.exp (-m * ((j : ℝ) + 1))

lemma Ordered.eventually_lt {f : ℕ → ℕ → ℂ} {z : ℂ} (h : Ordered f z)
    {r : ℝ} (hz : z.re < r) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop, (f k N).re < r := by
  obtain ⟨row, hrow, hlim⟩ := h
  have hb := ((Complex.continuous_re.tendsto z).comp hlim).eventually (gt_mem_nhds hz)
  filter_upwards [hrow, hb] with k hk hkr
  exact ((Complex.continuous_re.tendsto (row k)).comp hk).eventually (gt_mem_nhds hkr)

theorem StressTest.finite_of_sparse (ht : StressTest o T v) {m K : ℝ}
    (hw : Sparse T m K) : FiniteBound C o v m (K * Real.exp (-m) + 1) := by
  apply hw.mono
  intro j hj
  refine ((ht.measured j).eventually_lt (hj.trans_lt ?_)).mono (fun _ h => h.mono fun _ h' => h'.le)
  rw [mul_add, mul_one, Real.exp_add, add_mul, one_mul, mul_comm (Real.exp (-m * (j:ℝ))),
    ← mul_assoc]
  exact lt_add_of_pos_right _ (Real.exp_pos _)

theorem StressTest.sparse_of_finite (ht : StressTest o T v) {m K : ℝ}
    (hw : FiniteBound C o v m K) : Sparse T m (K * Real.exp m) := by
  apply hw.mono
  intro j hj
  rw [mul_assoc, ← Real.exp_add,
    show m + -m * ((j : ℝ) + 1) = -m * (j : ℝ) by ring]
  exact (ht.measured j).bound hj

theorem StressTest.sparse_iff_finite (ht : StressTest o T v) (m : ℝ) :
    (∃ K : ℝ, 0 ≤ K ∧ Sparse T m K) ↔ (∃ K : ℝ, 0 ≤ K ∧ FiniteBound C o v m K) := by
  constructor
  · rintro ⟨K,hK,hw⟩
    exact ⟨_, by positivity, ht.finite_of_sparse hw⟩
  · rintro ⟨K,hK,hw⟩
    exact ⟨_, by positivity, ht.sparse_of_finite hw⟩

end WilsonPair
