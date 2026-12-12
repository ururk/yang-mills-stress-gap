import FlowStep
import ScaleWindow

/-! A finite sequence of energy density bounds, in narrow pressure
bands at successive lattice sizes, suffices for the physical-size test. -/
noncomputable section
namespace Flow
open MeasureTheory YangMills YangMills.Wilson Filter Physical

variable {g : GaugeGroup} {μ : Measure g.image}

/-- The sequence can stop as soon as the desired coupling is covered. -/
def Reaches (μ : Measure g.image) (β : ℝ) (d : ℕ+) (K : ℝ) : Prop :=
  ∃ (n : ℕ) (b : ℕ → ℝ), b 0 = 0 ∧ (∀ j, 0 ≤ b j) ∧
    (∀ j < n, Control μ (size (j+1)) (b j) (b (j+1))) ∧
    β ∈ Set.Icc 0 (b n) ∧ (size n:ℝ) ≤ K * d.val

variable [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem climb (n : ℕ) (b : ℕ → ℝ) (h0 : b 0 = 0) (hp : ∀ j, 0 ≤ b j)
    (hs : ∀ j < n, Control μ (size (j+1)) (b j) (b (j+1))) :
    Passes μ (size n) (b n) := by
  induction n with
  | zero =>
    rintro β ⟨hl,hu⟩
    rw [h0] at hu
    rw [le_antisymm hu hl, zero]
    norm_num
  | succ n ih =>
    have hh := hs n n.lt_succ_self
    rw [size_next] at hh ⊢
    exact advance μ (size_ge n) (hp n) (ih (fun j hj => hs j (by omega))) hh

theorem Reaches.passes {β K : ℝ} {d : ℕ+} (h : Reaches μ β d K) :
    PassAt μ β d K := by
  obtain ⟨n,b,h0,hp,hs,hβ,hd⟩ := h
  exact ⟨_,size_ge n,hd,climb n b h0 hp hs β hβ⟩

theorem target_of_energy
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧
        ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
          Reaches run.family.haar (run.family.beta N p) (run.family.denominator N) K) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_window
  intro G hG
  obtain ⟨B,run,hr,K,hK,h⟩ := input G hG
  let _ := run.family.probability
  let _ := run.family.invariantHaar
  exact ⟨B,run,hr,K,hK,direct (h.mono fun _ hp => hp.mono fun _ hn => hn.passes)⟩

end Flow
