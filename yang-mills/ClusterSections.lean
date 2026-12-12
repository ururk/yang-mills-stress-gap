import ClusterFloor
import ClusterShort
import ClusterTarget

/-! Two-section sufficient conditions. On the short boxes the
amplitude has a good approximation of rank at most k. On the long
boxes opposite sections agree on a nearly uniform label. -/
noncomputable section
namespace Cluster
open YangMills YangMills.Wilson Pressure Filter MeasureTheory WilsonStrip
open scoped WilsonCut

variable {g : GaugeGroup} {C : WilsonFamily g}

def Long (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ) (d b k : ℕ+) (ε : ℝ) : Prop :=
  ∀ x : Box, cube 2 ≤ x → x ≤ cube (2*b.val) → ∀ i : Fin 4, x i = 2*b.val →
    Readable (Rect.prior g (Rect.oriented d x i) μ) (amplitude μ β d b x i) k ε

theorem plateau (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) (d b h k : ℕ+) {ε : ℝ} (hs : Short μ β d h k) (hl : Long μ β d b k ε) :
    Plateau (Rect.logZ μ β d) k (2*h.val) b.val ε :=
  ⟨short_start μ β d h k hs,read_floor μ β d b k hl⟩

def Sections (C : WilsonFamily g) (k h : ℕ+) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q ≤ 1/2 ∧ small k (2*h.val) q ∧
    ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      ∃ b : ℕ+, b.val = 3 * ((C.period p).val / 2) ∧
        @Short _ C.haar C.probability (C.beta N p) (C.denominator N) h k ∧
        @Long _ C.haar C.probability (C.beta N p) (C.denominator N) b k (q^(2*b.val))

theorem of_sections {k h : ℕ+} (hs : Sections C k h) : Test C k (2*h.val) := by
  let _ := C.probability
  let _ := C.invariantHaar
  obtain ⟨q,hq,hu,hb,hp⟩ := hs
  refine ⟨q,hq,hu,hb,hp.mono fun p ht => ht.mono ?_⟩
  rintro N ⟨b,he,h₁,h₂⟩
  have hh := plateau C.haar (C.beta N p) (C.denominator N) b h k h₁ h₂
  rw [he] at hh
  exact hh

theorem target_of_sections
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧
        ∃ k h : ℕ+, Sections run.family k h) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target
  intro G hg
  obtain ⟨B,run,hr,k,h,hs⟩ := input G hg
  exact ⟨B,run,hr,k,2*h.val,Nat.le_mul_of_pos_right _ h.property,of_sections hs⟩

end Cluster
