import BalanceLimit
import FlowStep
import SlicePressure

/-! The thermodynamic pressure per cell and the finite cube excess.
A cell of the pressure parametrization contains sixteen sites. -/
noncomputable section
namespace Balance
open Filter MeasureTheory Pressure
open YangMills (GaugeGroup Directions Axis)
open scoped Topology WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) (β : ℝ)

def pressure (t : ℕ) := normalized (Rect.logZ μ β 1) (cube t)

def bulk := ⨅ t : ℕ, pressure μ β (t+2)

theorem drop_eq {t : ℕ} (ht : 2 ≤ t) :
    Physical.drop μ β t =
    16 * (t:ℝ)^4 * (pressure μ β t - pressure μ β (2*t)) :=
  (cube_delta (Rect.logZ μ β 1) ht).symm

private theorem sites {t : ℕ} (ht : 2 ≤ t) :
    (Fintype.card (Rect.Site (Rect.sizes 1 (cube t))) : ℝ) = 16 * vol (cube t) := by
  have h (i : Axis) : (Rect.sizes 1 (cube t) i).val = 2*t := by
    simp [Rect.sizes, cube, max_eq_left (by omega : 1 ≤ t)]
  unfold Rect.Site
  rw [Fintype.card_pi, Nat.cast_prod]
  simp only [ZMod.card, h, Nat.cast_mul, Nat.cast_ofNat, Finset.prod_const,
    Finset.card_univ, show Fintype.card Axis = 4 from Fintype.card_fin 4]
  rw [show vol (cube t) = (t:ℝ)^4 by simp [vol,cube]]
  ring

variable [IsProbabilityMeasure μ]

private theorem bounded : BddBelow (Set.range fun t : ℕ => pressure μ β (t+2)) := by
  let F (v : g.image) := -β * (1 - v.val.val.trace.re / ((g.n+1:ℕ):ℝ))
  have hc : Continuous F := by
    have ht : Continuous (fun u : g.image => u.val.val) :=
      continuous_id.subtype_val.subtype_val
    exact continuous_const.mul (continuous_const.sub
      ((Complex.continuous_re.comp ht.matrix_trace).div_const _))
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  refine ⟨96 * F v, ?_⟩
  rintro _ ⟨n,rfl⟩
  let t := n+2
  let l := Rect.sizes 1 (cube t)
  have ht : 2 ≤ t := by unfold t; omega
  have hE (U : Rect.Configuration g l) :
      96 * F v * vol (cube t) ≤ -β * Rect.wilsonEnergy U := by
    calc
      _ = ∑ _ : Rect.Site l × Directions, F v := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          show Fintype.card Directions = 6 by decide, nsmul_eq_mul, Nat.cast_mul]
        unfold l
        rw [sites ht]
        push_cast
        ring
      _ ≤ _ := by
        rw [Rect.wilsonEnergy, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        exact hv (Set.mem_univ (Rect.plaquette U p.1 p.2.val.1 p.2.val.2))
  have hi : Integrable (fun U => Real.exp (-β * Rect.wilsonEnergy U)) (Rect.prior g l μ) :=
    (continuous_const.mul (Rect.continuous_energy g l)).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply (le_div_iff₀ (vol_pos (x:=cube t) (fun _ => ht))).mpr
  apply (Real.le_log_iff_exp_le (Rect.positive μ β l)).mpr
  calc
    _ = ∫ _ : Rect.Configuration g l, Real.exp (96 * F v * vol (cube t))
        ∂(Rect.prior g l μ) := by rw [integral_const, probReal_univ, one_smul]
    _ ≤ _ := integral_mono (integrable_const _) hi (fun U => Real.exp_le_exp.mpr (hE U))

variable [μ.IsHaarMeasure]

theorem pressure_mono {s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) :
    pressure μ β t ≤ pressure μ β s :=
  (Rect.pressure_law μ β 1).mono (x:=cube s) (y:=cube t) (fun _ => hs) (fun _ => hst)

theorem thermo : Tendsto (pressure μ β) atTop (𝓝 (bulk μ β)) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply tendsto_atTop_ciInf _ (bounded μ β)
  intro s t h
  exact pressure_mono μ β (by omega) (by omega)

theorem bulk_le {t : ℕ} (ht : 2 ≤ t) : bulk μ β ≤ pressure μ β t := by
  apply le_of_tendsto (thermo μ β)
  exact (eventually_ge_atTop t).mono fun _ h => pressure_mono μ β ht h

theorem lower {t : ℕ} (ht : 2 ≤ t) :
    Physical.drop μ β t ≤ 16 * (t:ℝ)^4 * (pressure μ β t - bulk μ β) := by
  rw [drop_eq μ β ht]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (bulk_le μ β (t:=2*t) (by omega)) _) (by positivity)

theorem drop_nonneg {t : ℕ} (ht : 2 ≤ t) : 0 ≤ Physical.drop μ β t := by
  rw [drop_eq μ β ht]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (pressure_mono μ β ht (by omega)))

theorem upper {t : ℕ} (ht : 2 ≤ t) (hs : Physical.drop μ β t ≤ 1/1000) :
    16 * (t:ℝ)^4 * (pressure μ β t - bulk μ β) ≤ 16/15 * Physical.drop μ β t := by
  let a (n : ℕ) := 2^n * t
  have ha0 : a 0 = t := by simp [a]
  have hstep (n) : a (n+1) = 2 * a n := by unfold a; rw [pow_succ']; ring
  have ha (n) : 2 ≤ a n := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hm : StrictMono a := strictMono_nat_of_lt_succ fun n => by
    rw [hstep]
    have := ha n
    omega
  have hd (n) : Physical.drop μ β (a n) ≤ Physical.drop μ β t := by
    induction n with
    | zero => rw [ha0]
    | succ n ih =>
      rw [hstep]
      have hsmall := ih.trans hs
      have hsq : Physical.drop μ β (2 * a n) ≤ 480 * (Physical.drop μ β (a n))^2 :=
        measured_double μ β 1 (ha n) hsmall
      exact hsq.trans ((show 480 * (Physical.drop μ β (a n))^2 ≤ Physical.drop μ β (a n)
        by nlinarith [drop_nonneg μ β (ha n)]).trans ih)
  let P (n : ℕ) := 16 * (t:ℝ)^4 * pressure μ β (a n)
  have hP : Tendsto P atTop (𝓝 (16 * (t:ℝ)^4 * bulk μ β)) :=
    ((thermo μ β).comp hm.tendsto_atTop).const_mul _
  have hdiff (n : ℕ) : P n - P (n+1) ≤ Physical.drop μ β t / 16^n := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (hd n)
    rw [drop_eq μ β (ha n)]
    unfold P
    rw [hstep, ← mul_sub]
    have hc : ((a n : ℕ):ℝ)^4 = 16^n * (t:ℝ)^4 := by
      unfold a
      push_cast
      rw [mul_pow, ← pow_mul, mul_comm n 4, pow_mul]
      norm_num
    rw [hc]
    exact le_of_eq (by ring)
  have hx := excess (drop_nonneg μ β ht) hP hdiff
  simpa only [P, ha0, mul_sub] using hx

end Balance
