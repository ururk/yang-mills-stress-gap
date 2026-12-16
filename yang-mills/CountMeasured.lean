import CountTarget
import CountMoments

/-! Express the full test using two unmarked partition functions and
normalized two-site Wilson correlations on the original periodic box. -/
noncomputable section
namespace Count
open Thermal WilsonStrip WilsonCut WilsonPair YangMills YangMills.Wilson Filter
open scoped WilsonCut Topology

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

def Observed (H : ℕ) (α b c : ℝ) (z : ℕ → ℝ)
    {I : Type} [Fintype I] (P : I → I → ℕ → ℝ) : Prop :=
  (∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ c * Real.log H ∧ (z t)^2 < (H:ℝ)^α * z (2*t)) ∧
  mass (signal P) ≤ (H:ℝ)^(-b) * (size I)^2

theorem of_observed {H : ℕ} {α b c : ℝ} {z : ℕ → ℝ} {I : Type} [Fintype I]
    {P P' : I → I → ℕ → ℝ} (h : Observed H α b c z P)
    (hm : ∀ x y j, 1 ≤ j → j ≤ 3 → P' x y j = z H * P x y j) :
    Polynomial H α b c z P' := by
  have he (x y) : signal P' x y = z H * signal P x y := by
    simp only [signal,curvature]
    norm_num
    rw [hm x y 1 le_rfl (by decide),hm x y 2 (by decide) (by decide),
      hm x y 3 (by decide) le_rfl]
    ring
  have hf : mass (signal P') = (z H)^2 * mass (signal P) := by
    simp only [mass,he,mul_pow,Finset.mul_sum]
  refine ⟨h.1,?_⟩
  rw [hf]
  exact (mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)).trans_eq (by ring)

def Measured (C : WilsonFamily g) (v : C.Token) (α b c : ℝ) (N p : ℕ) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (u : Fin r → Site (C.period p * C.denominator N)),
    (∀ x, u x timeAxis = 0) ∧ Observed ((C.period p).val/2) α b c (Z C N p)
      (fun x y => spatialMoment C v N p (u x) (u y))

theorem measured (L : WilsonData B C) (v : C.Token) {α b c : ℝ}
    (ev : ∀ p, Even (C.period p).val) :
    ∀ᶠ p in atTop, ∀ᶠ N in atTop, Measured C v α b c N p →
      AtVolume C L.regular v α b c N p := by
  let _ := C.probability
  filter_upwards [C.periodStrict.tendsto_atTop.eventually (eventually_ge_atTop 8)] with p hp
  filter_upwards [shifted_mixed L v] with N hN hw
  obtain ⟨r,hr,u,hu,h⟩ := hw
  have hH : (C.period p).val = 2*((C.period p).val/2) :=
    (Nat.mul_div_cancel' (even_iff_two_dvd.mp (ev p))).symm
  refine ⟨r,hr,u,hu,of_observed h ?_⟩
  intro x y j hj hj'
  exact hN p _ hH (by omega) _ _ (hu x) (hu y) j hj (by omega)

end Count
