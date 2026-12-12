import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2

/-! A counterexample to R2.H2. No assumptions on a hierarchy accompany its scalar
premise. The counterexample does not satisfy the physical hypotheses of the root. -/

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory TopologicalSpace
open scoped Classical Matrix.Norms.Frobenius

namespace FalseTransfer

noncomputable section

def identityLorentz : ProperLorentz :=
  ⟨1, by simp, fun _ => rfl, fun _ => Iff.rfl⟩

def composeLorentz (u v : ProperLorentz) : ProperLorentz :=
  ⟨u.val * v.val, by
    change LinearMap.det (u.val.val.toLinearMap.comp v.val.val.toLinearMap) = 1
    rw [LinearMap.det_comp, u.property.1, v.property.1, one_mul],
    fun x => (u.property.2.1 (v.val.val x)).trans (v.property.2.1 x),
    fun x => (u.property.2.2 (v.val.val x)).trans (v.property.2.2 x)⟩

abbrev nullSpace : HilbertSpace where
  carrier := PUnit

abbrev labels : FieldLabels where
  carrier := ℂ

def poincare : PoincareAction nullSpace labels where
  Symmetry := PoincareCoordinates
  one := ⟨(identityLorentz, 0)⟩
  mul := ⟨fun x y => (composeLorentz x.1 y.1, x.1.val.val y.2 + x.2)⟩
  onStates := fun _ => ContinuousLinearMap.id ℂ _
  onLabels := fun _ => LinearEquiv.refl ℂ _
  onTests := fun g f => SchwartzMap.compSubConstCLM ℂ g.2
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.1.val⁻¹) f)
  pureTranslation := fun x => (identityLorentz, x)
  identity := rfl
  composition := fun _ _ => rfl
  unitary := fun _ _ => rfl
  stronglyContinuous := fun _ => continuous_const
  coordinates := Homeomorph.refl _
  identityCoordinates := ⟨rfl, rfl⟩
  productCoordinates := fun _ _ => ⟨rfl, rfl⟩
  translationCoordinates := fun _ => ⟨rfl, rfl⟩
  pullback := fun _ _ _ => rfl
  translationZero := rfl
  translationAdd := by
    intro x y
    change (identityLorentz, x + y) = (composeLorentz identityLorentz identityLorentz, y + x)
    exact Prod.ext (Subtype.ext (one_mul _).symm) (add_comm x y)

def nullTheory : WightmanTheory nullSpace labels where
  fields := { domain := ⊤, vacuum := 0, field := 0 }
  adjointLabel := 0
  translations := {
    operator := fun _ => ContinuousLinearMap.id ℂ _
    identity := rfl
    add := fun _ _ => rfl
    unitary := fun _ _ => rfl
    stronglyContinuous := fun _ => continuous_const }
  energyMomentum := {
    projection := fun _ => 0
    empty := rfl
    univ := by ext x
    intersection := by intros; rfl
    selfAdjoint := by intros; simp
    countablyAdditive := fun _ _ _ _ => hasSum_zero
    diagonal := fun _ => 0
    finite := fun _ => inferInstance
    diagonalIdentity := by intros; simp }
  poincare := poincare
  translationCompatibility := fun _ => rfl

def nullHierarchy {g : GaugeGroup} (C : WilsonFamily g) : Hierarchy C where
  H := nullSpace
  labels := labels
  theory := nullTheory
  Field := fun _ => ℂ
  toLabel := fun _ => 0
  project := fun _ => ⟨0, 0⟩
  Character := Set.Icc (0 : ℝ) 1
  phaseMeasure := Measure.dirac ⟨0, by simp⟩
  selected := ⟨0, by simp⟩
  correlation := fun _ _ _ => 0
  continuation := fun _ _ _ => 0
  Channel := fun _ => Fin 0
  actor := fun _ _ => 0
  coefficient := fun _ _ _ _ _ => 0
  centeredTrace := 0

theorem fails_for_every_family {g : GaugeGroup} (C : WilsonFamily g) :
    ¬ PositiveFiniteMassGap (nullHierarchy C).theory := by
  rintro ⟨_, _, _, _, _, h⟩
  exact h rfl

def trivialGroup : GaugeGroup where
  n := 0
  image := ⊥
  imageClosed := by rw [Subgroup.coe_bot]; exact isClosed_singleton
  lieAlgebra := ⊥
  generates := by
    intro X
    rw [Submodule.mem_bot]
    constructor
    · rintro rfl t
      refine ⟨1, ?_⟩
      rw [smul_zero, NormedSpace.exp_zero]
      rfl
    · intro h
      have hfun : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => 1 := by
        funext t
        obtain ⟨u, hu⟩ := h t
        rw [← hu]
        have hu1 : u.val = 1 := Subgroup.mem_bot.mp u.property
        exact congrArg (fun q : UnitaryRepresentation 0 => q.val) hu1
      have hder : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X))
          (NormedSpace.exp ((0 : ℝ) • X) * X) (0 : ℝ) :=
        hasDerivAt_exp_smul_const X (0 : ℝ)
      rw [hfun, zero_smul, NormedSpace.exp_zero, one_mul] at hder
      exact hder.unique (hasDerivAt_const (0 : ℝ) 1)

def family (g : GaugeGroup) [CompactSpace g.image] : WilsonFamily g where
  period n := ⟨n + 1, Nat.succ_pos _⟩
  denominator n := ⟨n + 1, Nat.succ_pos _⟩
  periodStrict := fun _ _ h => Nat.succ_lt_succ h
  denominatorStrict := fun _ _ h => Nat.succ_lt_succ h
  beta := fun _ _ => 0
  haar := Measure.haarMeasure ⊤
  probability := by
    constructor
    simpa using (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts g.image)))
  invariantHaar := Measure.isHaarMeasure_haarMeasure _
  Token := Unit
  insertion := fun _ _ _ _ _ => 0

def exampleFamily : WilsonFamily trivialGroup := by
  letI : CompactSpace trivialGroup.image := by
    change CompactSpace (↥(⊥ : Subgroup (UnitaryRepresentation 0)))
    infer_instance
  exact family trivialGroup

theorem not_H2 : ¬ OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H2 := by
  intro h
  apply fails_for_every_family exampleFamily
  apply h trivialGroup exampleFamily (nullHierarchy exampleFamily)
  refine ⟨1, 20, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)]

end

end FalseTransfer
