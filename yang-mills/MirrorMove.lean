import MirrorUnitary

/-! A nonzero Lie algebra element gives a nonconstant one-parameter
subgroup. Its continuous Wilson trace cost takes every sufficiently
small nonnegative value. -/
noncomputable section
namespace Mirror
open YangMills (GaugeGroup)
open scoped Matrix.Norms.Frobenius

theorem small_move {g : GaugeGroup} (hg : g.IsSimple) :
    ∃ a : ℝ, 0 < a ∧ ∀ b ∈ Set.Icc 0 a, ∃ v : g.image, w v = b := by
  obtain ⟨X,hX,Y,_,hxy⟩ := hg.1
  have hx : X ≠ 0 := by
    rintro rfl
    simp at hxy
  let E := fun t : ℝ => NormedSpace.exp (t • X)
  have hd : HasDerivAt E X 0 := by
    simpa [E] using! hasDerivAt_exp_smul_const X (0:ℝ)
  have hm : ∃ t, E t ≠ 1 := by
    by_contra! h
    have he : E = fun _ => 1 := funext h
    rw [he] at hd
    exact hx (hd.unique (hasDerivAt_const _ _))
  obtain ⟨t,ht⟩ := hm
  let f := fun t : ℝ => 1 - (E t).trace.re / ((g.n+1 : ℕ) : ℝ)
  have hc : Continuous E := (differentiable_exp_smul_const ℝ X).continuous
  have hf : Continuous f :=
    continuous_const.sub ((Complex.continuous_re.comp hc.matrix_trace).div_const _)
  have h₀ : f 0 = 0 := by
    have hn : ((g.n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [f, E, zero_smul, NormedSpace.exp_zero, Matrix.trace_one, Fintype.card_fin,
      Complex.natCast_re, div_self hn, sub_self]
  have ht' : 0 < f t := by
    obtain ⟨v,hv⟩ := (g.generates X).mp hX t
    change v.val.val = E t at hv
    have hv' : v ≠ 1 := by
      rintro rfl
      exact ht hv.symm
    change 0 < 1 - (E t).trace.re / ((g.n+1 : ℕ) : ℝ)
    rw [← hv]
    exact w_pos hv'
  refine ⟨f t, ht', ?_⟩
  intro b hb
  have hs := intermediate_value_uIcc (a := 0) (b := t) hf.continuousOn
  rw [h₀, Set.uIcc_of_le ht'.le] at hs
  obtain ⟨s,_,hs'⟩ := hs hb
  obtain ⟨v,hv⟩ := (g.generates X).mp hX s
  change v.val.val = E s at hv
  exact ⟨v, by unfold w; rw [hv]; exact hs'⟩

end Mirror
