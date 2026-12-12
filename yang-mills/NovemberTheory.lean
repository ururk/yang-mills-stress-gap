import YangMills.Existence
import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-!
Transfer the public November construction's data into the independent OMA definitions.
All carriers, fields and spectral projections are preserved literally.
-/
noncomputable section
namespace November
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

abbrev source (g : GaugeGroup) : YangMills.GaugeGroup :=
  ⟨g.n, g.image, g.imageClosed, g.lieAlgebra, g.generates⟩

variable {g : GaugeGroup}

abbrev family (C : YangMills.WilsonFamily (source g)) : WilsonFamily g :=
  ⟨C.period, C.denominator, C.periodStrict, C.denominatorStrict, C.beta,
    C.haar, C.probability, C.invariantHaar, C.Token, C.insertion⟩

variable {C : YangMills.WilsonFamily (source g)}

theorem regular (h : YangMills.WilsonRegularity C) : WilsonRegularity (family C) :=
  ⟨h.running, h.continuous, h.invariant, h.localSupport⟩

abbrev hilbert (H : YangMills.HilbertSpace) : HilbertSpace :=
  @OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.HilbertSpace.mk H.carrier H.normedAddCommGroup H.innerProductSpace H.completeSpace

abbrev labels (L : YangMills.FieldLabels) : FieldLabels :=
  @FieldLabels.mk L.carrier L.addCommGroup L.module

variable {H : YangMills.HilbertSpace} {L : YangMills.FieldLabels}

abbrev fields (F : YangMills.FieldSystem H L) : FieldSystem (hilbert H) (labels L) :=
  ⟨F.domain, F.vacuum, F.field⟩

abbrev translations (A : YangMills.TranslationAction H) : TranslationAction (hilbert H) :=
  ⟨A.operator, A.identity, A.add, A.unitary, A.stronglyContinuous⟩

abbrev energy (E : YangMills.EnergyMomentumMeasure H) : EnergyMomentumMeasure (hilbert H) :=
  ⟨E.projection, E.empty, E.univ, E.intersection, E.selfAdjoint, E.countablyAdditive,
    E.diagonal, E.finite, E.diagonalIdentity⟩

abbrev poincare (P : YangMills.PoincareAction H L) : PoincareAction (hilbert H) (labels L) :=
  @PoincareAction.mk (hilbert H) (labels L) P.Symmetry P.one P.mul P.topology P.onStates P.onLabels P.onTests
    P.pureTranslation P.identity P.composition P.unitary P.stronglyContinuous
    P.coordinates P.identityCoordinates P.productCoordinates P.translationCoordinates
    P.pullback P.translationZero P.translationAdd

abbrev theory (W : YangMills.WightmanTheory H L) : WightmanTheory (hilbert H) (labels L) :=
  ⟨fields W.fields, W.adjointLabel, translations W.translations, energy W.energyMomentum,
    poincare W.poincare, W.translationCompatibility⟩

theorem vector_eq (F : YangMills.FieldSystem H L) (w : List (L.carrier × YangMills.TestFunction)) :
    (fields F).vector w = F.vector w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    exact congrArg (F.field a.1 a.2) ih

theorem expectation_eq (F : YangMills.FieldSystem H L) {n : ℕ}
    (v : Fin n → L.carrier) (t : Fin n → YangMills.TestFunction) :
    (fields F).vacuumExpectation v t = F.vacuumExpectation v t := by
  unfold FieldSystem.vacuumExpectation YangMills.FieldSystem.vacuumExpectation
  exact congrArg (fun x : F.domain => inner ℂ F.vacuum.1 x.1) (vector_eq F _)

theorem domain {F : YangMills.FieldSystem H L} (d : F.DomainAxioms) :
    (fields F).DomainAxioms := by
  refine ⟨d.normalizedVacuum, d.denseDomain, ?_, d.tempered⟩
  simp only [vector_eq]
  exact d.cyclicVacuum

theorem wightman {W : YangMills.WightmanTheory H L} (h : W.Axioms) :
    (theory W).Axioms :=
  ⟨⟨h.w0.spectralRepresentation, h.w0.positiveEnergy, h.w0.uniqueVacuum⟩,
    ⟨domain h.w1.domain, h.w1.adjoint⟩,
    ⟨h.w2.labelIdentity, h.w2.labelComposition, h.w2.domainInvariant, h.w2.vacuumInvariant,
      h.w2.fieldCovariance⟩, ⟨h.w3.locality⟩⟩

abbrev hierarchy (T : YangMills.Hierarchy C) : Hierarchy (family C) :=
  @Hierarchy.mk g (family C) (hilbert T.H) (labels T.labels) (theory T.theory) T.Field T.fieldAdd T.fieldSpace
    T.fieldFinite T.toLabel T.project T.Character T.characterMetric T.characterSets
    T.characterBorel T.characterCompact T.phaseMeasure T.selected T.correlation
    T.continuation T.Channel T.finiteChannels T.channelField T.coefficient T.centeredTrace

variable {T : YangMills.Hierarchy C}

theorem reconstruct (h : T.Reconstructed) : (hierarchy T).Reconstructed := by
  refine ⟨wightman h.axioms, h.faithful, h.injective, h.acts, h.covers, h.represents,
    h.normalized, h.fullSupport, h.permutation, h.smooth, h.characterContinuity,
    h.mixture, h.analytic, h.root, ?_⟩
  intro n v height hm tests
  have hb := h.boundary v height hm tests
  rw [← expectation_eq] at hb
  exact hb

theorem ope (h : T.OperatorProductExpansion) : (hierarchy T).OperatorProductExpansion :=
  ⟨h.coefficients, h.remainder⟩

end November
