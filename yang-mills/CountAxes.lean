import CountPressure

/-! How to retain reflected partners when selecting the hierarchy.
The extra raw symmetry laws are local to a degree-four coefficient space. -/
noncomputable section
namespace Count
open WilsonPair YangMills YangMills.Wilson YangMills.Reconstruction Filter

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ}

abbrev Four (L : WilsonData B C) := RawSpace (L.raw.width 4)

def tag (L : WilsonData B C) (u : Four L) := L.raw.token ⟨4,u⟩

/-- J is the reflection adjoint for axis zero. R is the unsigned swap.
Only preservation of the time-time stress fiber is needed on the quotient. -/
structure Axes (L : WilsonData B C) (T : Hierarchy C) where
  J : Four L →ₛₗ[starRingEnd ℂ] Four L
  R : Four L → Four L
  twice : Function.Involutive J
  commute (u : Four L) : J (L.raw.os 4 u) = L.raw.os 4 (J u)
  exchange (u : Four L) : L.raw.os 4 (R u) = R (J u)
  tensor (u : Four L) : T.project (tag L u) = density T →
    T.project (tag L (J u)) = density T
  rotated (u : Four L) : Symmetry C (tag L u) (tag L (R u))

private theorem avg_projects (hc : ContinuumLimit lattice values o T)
    {u v : Four lattice} (hu : T.project (tag lattice u) = density T)
    (hv : T.project (tag lattice v) = density T) :
    T.project (tag lattice ((2 : ℂ)⁻¹ • (u + v))) = density T := by
  obtain ⟨π,hπ⟩ := hc.adjoints.quotient 4
  unfold tag at hu hv ⊢
  have he (a : Four lattice) (ha : T.project (lattice.raw.token ⟨4,a⟩) = density T) :
      π a = T.stress timeAxis timeAxis :=
    eq_of_heq (Sigma.mk.inj ((hπ a).symm.trans ha)).2
  rw [hπ,map_smul,map_add,he u hu,he v hv,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  rfl

private theorem os_projects (hc : ContinuumLimit lattice values o T)
    (u : Four lattice) (hu : T.project (tag lattice u) = density T) :
    T.project (tag lattice (lattice.raw.os 4 u)) = density T := by
  obtain ⟨π,hπ⟩ := hc.adjoints.quotient 4
  obtain ⟨P⟩ := hc.vacuumSectors
  have h := (P.source T.selected).stressAdjoint timeAxis timeAxis
  rw [(P.source T.selected).commonAdjoint] at h
  have ha : T.theory.adjointLabel (T.toLabel 4 (T.stress timeAxis timeAxis)) =
      T.toLabel 4 (T.stress timeAxis timeAxis) := by
    simpa [minkowskiStress,wickAxis] using h
  have he := hc.adjoints.respects (lattice.raw.token ⟨4,u⟩)
  unfold WilsonData.physicalLabel at he
  unfold tag at hu ⊢
  rw [← lattice.raw.tokenOS,hπ,hu] at he
  rw [hπ, hc.reconstruction.injective 4 (show T.toLabel 4 (π (lattice.raw.os 4 u)) =
    T.toLabel 4 (T.stress timeAxis timeAxis) from he.trans ha)]
  rfl

theorem paired_of_axes (hc : ContinuumLimit lattice values o T) (A : Axes lattice T) :
    Paired C T := by
  obtain ⟨v,hv⟩ := hc.adjoints.covers (density T)
  obtain ⟨⟨d,u⟩, rfl⟩ := lattice.raw.onto v
  have hd : d = 4 := by
    obtain ⟨π,hπ⟩ := hc.adjoints.quotient d
    exact congrArg Sigma.fst ((hπ u).symm.trans hv)
  subst d
  let a := (2:ℂ)⁻¹ • (u + A.J u)
  let b := (2:ℂ)⁻¹ • (a + lattice.raw.os 4 a)
  have htwo : starRingEnd ℂ (2:ℂ)⁻¹ = (2:ℂ)⁻¹ := by
    rw [map_inv₀, show (2:ℂ) = 1+1 by norm_num, map_add, map_one]
  have ha : A.J a = a := by
    simp only [a,map_smulₛₗ,map_add,A.twice u,htwo]
    rw [add_comm]
  have hb : A.J b = b := by
    simp only [b,map_smulₛₗ,map_add,A.commute,ha,htwo]
  have hπ : T.project (tag lattice a) = density T :=
    avg_projects hc hv (A.tensor u hv)
  refine ⟨tag lattice b,tag lattice (A.R b),avg_projects hc hπ (os_projects hc a hπ),
    symmetrize lattice 4 a,?_,A.rotated b⟩
  have hstar : lattice.starToken (tag lattice (A.R b)) = tag lattice (A.R b) := by
    unfold tag
    rw [← lattice.raw.tokenOS,A.exchange,hb]
  have hh := lattice.reflection (tag lattice (A.R b))
  rw [hstar] at hh
  exact hh

/-- Make the selection with both conclusions still visible. -/
def WithAxes (B : Maxwell.Reference g) (C : WilsonFamily g) : Prop :=
  WilsonTrajectory B C ∧ ∃ (L : WilsonData B C) (V : PeriodPointTable C),
    FixedPointReturns C V ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ W : VolumeChoice C,
      ContinuumLimit L V (p ∘ W.indices) W.hierarchy ∧ Nonempty (Axes L W.hierarchy)

theorem select_partners (h : WithAxes B C) :
    ∃ run : Construction g, run.family = C ∧ run.Realizes B ∧ Partners run := by
  obtain ⟨ht,L,V,hf,each⟩ := h
  let sel := fun p hi => (each p hi).choose
  refine ⟨⟨C,sel⟩,rfl,⟨ht,L,V,hf,fun p hi => (each p hi).choose_spec.1⟩,?_⟩
  intro p hi
  exact paired_of_axes (each p hi).choose_spec.1 (each p hi).choose_spec.2.some

theorem target_of_axes
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (C : WilsonFamily (November.source G)), WithAxes B C ∧ Window C) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_short
  intro G hG
  obtain ⟨B,C,h,hw⟩ := input G hG
  obtain ⟨run,rfl,hr,hp⟩ := select_partners h
  exact ⟨B,run,hr,hp,hw⟩

end Count
