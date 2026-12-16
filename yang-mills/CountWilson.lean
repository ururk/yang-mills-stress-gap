import CountKernel
import CountLimit
import CountPolynomial
import CountPullWilson

/-! A test on one fixed token and any list of spatial translates.
Use the physical insertions only at separations 2, 4, 6 in the test.
All marks use the original spatial volume and the same bare coupling. -/
noncomputable section
namespace Count
open Thermal WilsonStrip WilsonCut WilsonPair YangMills YangMills.Wilson Filter
open scoped WilsonCut Topology

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

def positions (C : WilsonFamily g) (hr : WilsonRegularity C) (v : C.Token)
    (N p : ℕ) {r : ℕ} (u : Fin r → Site (C.period p * C.denominator N)) :=
  let _ := C.probability
  mixed (law C N p) (WilsonStrip.empty C N p)
    (fun x => shifted C hr v N p (u x)) ((C.period p).val/2)

def AtVolume (C : WilsonFamily g) (hr : WilsonRegularity C) (v : C.Token)
    (α b c : ℝ) (N p : ℕ) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (u : Fin r → Site (C.period p * C.denominator N)),
    (∀ x, u x timeAxis = 0) ∧
      Polynomial ((C.period p).val/2) α b c (Z C N p) (positions C hr v N p u)

theorem controls (L : WilsonData B C) {v : C.Token} (hv : Reflected C v)
    (ev : ∀ p, Even (C.period p).val)
    {α b c : ℝ} (ha : 0 ≤ α) (hb : 2*α < b) (hc : 0 < c) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ p in atTop, ∀ᶠ N in atTop, AtVolume C L.regular v α b c N p →
        Count.Control C v q err N p := by
  let _ := C.probability
  obtain ⟨q,hq,hq',err,he,hs⟩ := schedules ha hb hc
  have hp : Tendsto (fun p => (C.period p).val/2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [C.periodStrict.tendsto_atTop.eventually (eventually_ge_atTop (k*2))] with p hp
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hp
  refine ⟨q,hq,hq',err,he,?_⟩
  filter_upwards [hp.eventually hs] with p hP
  filter_upwards [shifted_represents L hv] with N hN hvol n hn h
  let H := (C.period p).val/2
  have hH : (C.period p).val = 2*H :=
    (Nat.mul_div_cancel' (even_iff_two_dvd.mp (ev p))).symm
  obtain ⟨r,hr,u,hu,hw⟩ := hvol
  let _ : NeZero r := ⟨hr.ne'⟩
  have hz : 0 < Z C N p H := positive_partition C N p H (by unfold H; omega)
  obtain ⟨t,ht⟩ := hP.2 _ _ _ hz hw
  have hrep := hN p H hH (by unfold H; omega)
  have result := Count.normalized (law C N p) (M:=fun x => shifted C L.regular v N p (u x))
    (fun x => hrep _ (hu x)) hn h hq hq'.le hP.1 ht
  simpa only [curvature, delta, show 2*(n+1) = 2*n+2 by omega,
    show 2*(n+2) = 2*n+4 by omega] using result

end Count
