import PressureCompare
import PressureLink

/-! A sufficient fixed-scale estimate, with the option of removing
an auxiliary factor whose log is asymptotically affine in the volume. -/
noncomputable section
namespace WilsonStrip
open YangMills YangMills.Wilson Pressure MeasureTheory Filter

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- The same group, Haar law and test size are used throughout. Only
the bare coupling, lattice denominator and affine correction can vary. -/
def Compared (C : WilsonFamily g) (s : ℕ) : Prop :=
  ∃ (g' : GaugeGroup) (μ : Measure g'.image), IsProbabilityMeasure μ ∧ μ.IsHaarMeasure ∧
    ∃ᶠ p : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      ∃ (β : ℝ) (d : ℕ+), test (Rect.logZ μ β d) s ≤ 1/1000 ∧
        Fits (boxes C N p) (Rect.logZ μ β d) ((C.period p).val / 2) ε

/-- The special case without an auxiliary factor. -/
def Direct (C : WilsonFamily g) (s : ℕ) : Prop :=
  ∃ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, test (boxes C N p) s ≤ 1/1000

theorem Direct.compared {s : ℕ} (h : Direct C s) : Compared C s := by
  refine ⟨g,C.haar,C.probability,C.invariantHaar,h.mono ?_⟩
  intro p hp ε he
  exact hp.mono fun N hN => ⟨C.beta N p,C.denominator N,hN,fits_self _ _ he⟩

theorem estimate {s : ℕ} (hs : 2 ≤ s) (ev : ∀ p, Even (C.period p).val)
    (h : Compared C s) :
    ∃ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      defect C N p < Real.exp (-Pressure.rate s * (C.period p).val) := by
  obtain ⟨g',μ,hμ,hh,h⟩ := h
  refine (h.and_eventually (C.periodStrict.tendsto_atTop.eventually (eventually_ge_atTop (2*s)))).mono ?_
  intro p hp
  let H := (C.period p).val / 2
  have he : (C.period p).val = 2*H := (Nat.mul_div_cancel' (even_iff_two_dvd.mp (ev p))).symm
  have hH : s ≤ H := by have := hp.2; omega
  have hε : 0 < Real.exp (-Pressure.rate s * (2 * H)) / 16 := by positivity
  refine (hp.1 _ hε).mono ?_
  rintro N ⟨β,d,hb,hf⟩
  rw [box_ratio C N p he (hs.trans hH), he, Nat.cast_mul,Nat.cast_ofNat]
  exact compare_seed μ β d hs hH hb hf

theorem exponential_of_seed {s : ℕ} (hs : 2 ≤ s) (ev : ∀ p, Even (C.period p).val)
    (h : Compared C s) : Exponential C :=
  ⟨Pressure.rate s,rate_pos hs,estimate hs ev h⟩

theorem target_of_seed
    (input : ∀ g : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.GaugeGroup,
      g.IsSimple → ∃ (B : Maxwell.Reference (November.source g))
        (run : Construction (November.source g)), run.Realizes B ∧
        ∃ s : ℕ, 2 ≤ s ∧ Compared run.family s) :
    type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  apply target_of_defect
  intro g hg
  obtain ⟨B,run,hr,s,hs,hc⟩ := input g hg
  refine ⟨B,run,hr,exponential_of_seed hs ?_ hc⟩
  intro p
  obtain ⟨traj,_⟩ := hr
  exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (traj.periodFour p))

end WilsonStrip
