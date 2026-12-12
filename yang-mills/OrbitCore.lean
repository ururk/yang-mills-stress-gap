import OrbitShellLog
import OrbitTarget

/-! The shell version of the finite-volume test has exactly the same
bounded-window existence condition on a running trajectory. -/
noncomputable section
namespace Orbit
open YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

def CoreWindow (C : WilsonFamily g) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    ∃ t : ℕ, 2 ≤ t ∧ (t:ℝ) ≤ K * (C.denominator N).val ∧
      core C.haar (C.beta N p) t ≤ 1/2000

theorem running_core (hg : g.IsSimple) (W : WilsonData B C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p t,
      |Physical.drop C.haar (C.beta N p) t - core C.haar (C.beta N p) t| < ε := by
  let _ := C.probability
  let _ := C.invariantHaar
  obtain ⟨b,hb⟩ := eventually_atTop.1 (core_error C.haar hg he)
  filter_upwards [late_beta W b] with N hN p
  exact hb _ (hN p)

theorem core_iff (hg : g.IsSimple) (W : WilsonData B C) : CoreWindow C ↔ Window C := by
  let _ := C.probability
  let _ := C.invariantHaar
  have hh := running_core hg W (show (0:ℝ) < 1/50000 by norm_num)
  rw [window_iff W]
  constructor
  · rintro ⟨K,hK,h⟩
    refine ⟨K,hK,h.mono fun p hp => (hp.and_eventually hh).mono ?_⟩
    rintro N ⟨⟨t,ht,hu,hs⟩,hf⟩
    refine ⟨t,ht,hu,?_⟩
    linarith only [hs,(abs_lt.mp (hf p t)).2]
  · rintro ⟨K,hK,h⟩
    refine ⟨2*K,by positivity,h.mono fun p hp => (hp.and_eventually hh).mono ?_⟩
    rintro N ⟨⟨t,ht,hu,hs⟩,hf⟩
    refine ⟨2*t,by omega,?_,?_⟩
    · push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hu (by norm_num)
    · linarith only [Flow.improve C.haar ht hs,(abs_lt.mp (hf p (2*t))).1]

theorem target_of_shell
    (input : ∀ G : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      G.IsSimple → ∃ (B : Maxwell.Reference (November.source G))
        (run : Construction (November.source G)), run.Realizes B ∧ CoreWindow run.family) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_sublevel
  intro H hH
  obtain ⟨b,r,hr,hw⟩ := input H hH
  obtain ⟨W,_⟩ := hr.2
  exact ⟨b,r,hr,(core_iff (g:=November.source H) hH W).mp hw⟩

end Orbit
