import WilsonPhase

/-! Build a fixed microscopic representative with the reflection symmetry
needed in the transfer argument. It has the original grade-four projection. -/
noncomputable section
namespace WilsonPair
open YangMills YangMills.Wilson YangMills.Reconstruction
open Filter

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {T : Hierarchy C} {o : ℕ → ℕ}

def Reflected (C : WilsonFamily g) (v : C.Token) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ p x U, C.insertion N p v (timeMirror x) U =
    star (C.insertion N p v x (timeMirrorLinks U))

lemma symmetrize (lattice : WilsonData B C) (d : ℕ) (u : RawSpace (lattice.raw.width d)) :
    Reflected C (lattice.raw.token ⟨d, (2 : ℂ)⁻¹ • (u + lattice.raw.os d u)⟩) := by
  let v := lattice.raw.token ⟨d, u⟩
  have h (N p x U) :
      C.insertion N p (lattice.raw.token ⟨d, (2 : ℂ)⁻¹ • (u + lattice.raw.os d u)⟩) x U =
        (2 : ℂ)⁻¹ * (C.insertion N p v x U + C.insertion N p (lattice.starToken v) x U) := by
    have lin := lattice.raw.linear N p d x U
    exact (lin.map_smul _ _).trans (by rw [lin.map_add, lattice.raw.tokenOS]; rfl)
  filter_upwards [lattice.reflection v, lattice.reflection (lattice.starToken v)] with N h₁ h₂
  intro p x U
  have he := h₂ p x U
  rw [lattice.star_involutive v] at he
  rw [h, h, he, h₁ p x U]
  simp [star_mul', add_comm]

theorem reflected_field (hc : ContinuumLimit lattice values o T) (a : T.Field 4)
    (ha : T.theory.adjointLabel (T.toLabel 4 a) = T.toLabel 4 a) :
    ∃ v : C.Token, T.project v = ⟨4, a⟩ ∧ Reflected C v := by
  obtain ⟨v, hv⟩ := hc.adjoints.covers ⟨4, a⟩
  obtain ⟨⟨d, u⟩, rfl⟩ := lattice.raw.onto v
  have hd : d = 4 := by
    obtain ⟨π, hπ⟩ := hc.adjoints.quotient d
    exact congrArg Sigma.fst ((hπ u).symm.trans hv)
  subst d
  obtain ⟨π, hπ⟩ := hc.adjoints.quotient 4
  have hu : π u = a :=
    eq_of_heq (Sigma.mk.inj ((hπ u).symm.trans hv)).2
  have hos : π (lattice.raw.os 4 u) = a := by
    have he := hc.adjoints.respects (lattice.raw.token ⟨4, u⟩)
    unfold WilsonData.physicalLabel at he
    rw [← lattice.raw.tokenOS, hπ, hv] at he
    exact hc.reconstruction.injective 4 (he.trans ha)
  refine ⟨_, ?_, symmetrize lattice 4 u⟩
  rw [hπ, map_smul, map_add, hu, hos, ← two_smul ℂ a, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem reflected_energy (hc : ContinuumLimit lattice values o T) :
    ∃ v : C.Token, T.project v = ⟨4, T.stress timeAxis timeAxis⟩ ∧ Reflected C v := by
  obtain ⟨P⟩ := hc.vacuumSectors
  have h := (P.source T.selected).stressAdjoint timeAxis timeAxis
  rw [(P.source T.selected).commonAdjoint] at h
  apply reflected_field hc
  simpa [minkowskiStress, wickAxis] using h

end WilsonPair
