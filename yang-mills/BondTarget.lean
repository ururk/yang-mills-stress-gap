import BondError
import ScaleWindow

/-! A finite sum of exchange-invariant terms. The partition of links
can differ between terms. Only the integral of the absolute remainder
enters the test. -/
noncomputable section
namespace Bond
open Filter MeasureTheory Slice YangMills YangMills.Wilson
open scoped WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

def Cut (h : ℕ+) (P : Rect.Edge l → Prop) :=
  (∀ e, level (3*h.val) e → P e) ∧ (∀ e, level h.val e → ¬ P e)

def Piecewise (h : ℕ+) (u : Twins g l → ℝ) : Prop :=
  Continuous u ∧ ∃ P : Rect.Edge l → Prop, Cut h P ∧ ∀ z, u (flipAt P z) = u z

theorem sum_cancels (μ : Measure g.image) [IsProbabilityMeasure μ]
    {h : ℕ+} (hl : (l timeAxis).val = 2*2*h.val)
    {I : Type} [Fintype I] {u : I → Twins g l → ℝ} (hu : ∀ j, Piecewise h (u j)) :
    Cancels μ h (fun z => ∑ j, u j z) := by
  apply cancel_sum μ Finset.univ u (fun j _ => (hu j).1)
  intro j _
  obtain ⟨hc,P,⟨ha,hb⟩,hi⟩ := hu j
  exact exchange μ hl hc P ha hb hi

def Approx (μ : Measure g.image) (β : ℝ) (h : ℕ+) (i : Fin 4) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u : I → Twins g (shape h i) → ℝ),
    (∀ j, Piecewise h (u j)) ∧ error μ β (fun z => ∑ j, u j z) ≤ 1/60001

theorem criterion (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) (h : ℕ+) (ha : ∀ i, Approx μ β h i) :
    Physical.drop μ β (2*h.val) ≤ 1/1000 := by
  apply pass μ β h
  intro i
  obtain ⟨I,hI,u,hu,he⟩ := ha i
  exact ⟨_,continuous_finsetSum _ (fun j _ => (hu j).1),
    sum_cancels μ (shape_time h i) hu, he⟩

def Window (C : WilsonFamily g) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop, ∃ h : ℕ+,
    (2:ℝ) * h.val ≤ K * (C.denominator N).val ∧ ∀ i, Approx C.haar (C.beta N p) h i

theorem tracks {C : WilsonFamily g} (hw : Window C) :
    ∃ K : ℝ, 0 < K ∧ Physical.Tracks C K := by
  let _ := C.probability
  let _ := C.invariantHaar
  obtain ⟨K,hK,hp⟩ := hw
  refine ⟨K,hK,Physical.direct (hp.mono fun p hN => hN.mono ?_)⟩
  rintro N ⟨h,hs,hi⟩
  exact ⟨_,Nat.le_mul_of_pos_right 2 h.property,by push_cast; exact hs,criterion _ _ h hi⟩

theorem target
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧ Window run.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply Physical.target_of_window
  intro G hG
  obtain ⟨B,run,hr,hw⟩ := input G hG
  exact ⟨B,run,hr,tracks hw⟩

end Bond
