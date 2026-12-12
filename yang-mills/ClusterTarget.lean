import ClusterSeed
import PressureTarget

/-! A sufficient condition allowing any fixed positive integer
multiplicity, and errors tending to zero at each fixed period. -/
noncomputable section
namespace Cluster
open YangMills YangMills.Wilson Filter MeasureTheory Pressure WilsonStrip

variable {g : GaugeGroup} {C : WilsonFamily g} {s : ℕ} {k : ℕ+}

def Test (C : WilsonFamily g) (k : ℕ+) (s : ℕ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q ≤ 1/2 ∧ small k s q ∧
    ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      let b := 3 * ((C.period p).val / 2)
      Plateau (boxes C N p) k s b (q^(2*b))

theorem of_arbitrary (hs : 2 ≤ s)
    (h : ∃ᶠ p in atTop, ∀ ε : ℝ, 0 < ε → ∃ᶠ N in atTop,
      Plateau (boxes C N p) k s (3 * ((C.period p).val / 2)) ε) :
    Test C k s := by
  obtain ⟨q,hq,hu,hm⟩ := choose k s hs
  exact ⟨q,hq,hu,hm,h.mono fun p hp => hp _ (pow_pos hq _)⟩

theorem exponential (hs : 2 ≤ s) (ev : ∀ p, Even (C.period p).val)
    (ht : Test C k s) : Exponential C := by
  let _ := C.probability
  let _ := C.invariantHaar
  obtain ⟨q,hq,hu,hm,h⟩ := ht
  refine ⟨Pressure.rate s,rate_pos hs,?_⟩
  refine (h.and_eventually (C.periodStrict.tendsto_atTop.eventually
    (eventually_ge_atTop (2*s)))).mono ?_
  intro p hp
  let H := (C.period p).val / 2
  have he : (C.period p).val = 2*H := (Nat.mul_div_cancel' (even_iff_two_dvd.mp (ev p))).symm
  have hH : s ≤ H := by have := hp.2; omega
  refine hp.1.mono ?_
  intro N hn
  rw [box_ratio C N p he (hs.trans hH), he, Nat.cast_mul, Nat.cast_ofNat]
  exact finite C.haar (C.beta N p) (C.denominator N) k hs hH hq hu hm hn

theorem target
    (input : ∀ g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      g.IsSimple → ∃ (B : Maxwell.Reference (November.source g))
        (run : Construction (November.source g)), run.Realizes B ∧
        ∃ (k : ℕ+) (s : ℕ), 2 ≤ s ∧ Test run.family k s) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_defect
  intro g hg
  obtain ⟨B,run,hr,k,s,hs,hc⟩ := input g hg
  refine ⟨B,run,hr,exponential hs ?_ hc⟩
  intro p
  obtain ⟨traj,_⟩ := hr
  exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (traj.periodFour p))

end Cluster
