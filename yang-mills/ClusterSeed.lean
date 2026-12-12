import ClusterLaw
import PressureCompare

/-! From one corrected cube test and an approximate lower bound on
a finite range to the original unmarked three-length comparison. -/
noncomputable section
namespace Cluster
open Pressure MeasureTheory
open YangMills (GaugeGroup timeAxis)
open scoped WilsonCut

def small (k : ℕ+) (s : ℕ) (q : ℝ) : Prop :=
  factor k * (64 * (s:ℝ)^4 * q^s) ≤ 1/2000

theorem choose (k : ℕ+) (s : ℕ) (hs : 2 ≤ s) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1/2 ∧ small k s q := by
  have hk := factor_pos k
  have ht : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  let A := factor k * (64 * (s:ℝ)^4)
  have ha : 0 < A := by unfold A; positivity
  let q := min (1/2) (1/2000 / A)
  have hq : 0 < q := by unfold q; positivity
  have hu : q ≤ 1/2 := min_le_left _ _
  refine ⟨q,hq,hu,?_⟩
  have he : q^s ≤ 1/2000 / A :=
    (pow_le_of_le_one hq.le (by linarith) (by omega : s ≠ 0)).trans (min_le_right _ _)
  unfold small
  rw [← mul_assoc, mul_comm _ (q^s)]
  exact (le_div_iff₀ ha).mp he

theorem seed {f : Box → ℝ} {k : ℕ+} {s b : ℕ} {q : ℝ} (hs : 2 ≤ s) (hb : 2*s ≤ b)
    (h : Start f k s) (hq : 0 < q) (hu : small k s q) :
    delta (corrected f k q ∘ clip b) s ≤ 1/1000 := by
  have h0 : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : delta (corrected f k q ∘ clip b) s =
      factor k * (test f s - 15*Real.log (k.val:ℝ)) +
      factor k * (64 * (s:ℝ)^4 * (q^s - q^(2*s))) := by
    have hv (m : ℕ) : vol (cube m) = (m:ℝ)^4 := by simp [vol,cube]
    have hw (m : ℕ) : pad q (cube m) = 4 * q^m := by simp [pad,cube]
    rw [delta, Function.comp_apply,Function.comp_apply,
      clip_eq (show cube s ≤ cube b from fun _ => show s ≤ b by omega),
      clip_eq (show cube (2*s) ≤ cube b from fun _ => hb)]
    simp only [corrected,test,hv,hw,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  rw [he]
  unfold Start at h
  unfold small at hu
  have hp := mul_nonneg (factor_pos k).le
    (mul_nonneg (show 0 ≤ 64 * (s:ℝ)^4 by positivity) (pow_nonneg hq.le (2*s)))
  linarith only [h,hu,hp]

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) (d k : ℕ+) {q : ℝ} {H s : ℕ}

theorem last_slope (hH : 2 ≤ H) {ε : ℝ} (hf : Floor (Rect.logZ μ β d) k (3*H) ε) :
    2 * residual (Rect.logZ μ β d) H ≤ gap (Rect.logZ μ β d) k (cube H) timeAxis + ε := by
  have hx := (show cube 2 ≤ cube H from fun _ => hH).trans (frame_start (by decide : 1 ≤ 2) H)
  have hy : frame H 3 ≤ cube (2*(3*H)) := by
    intro j
    simp only [frame,cube,Function.update_apply]
    split <;> omega
  have hl := hf (frame H 3) (hx.trans (frame_grow (by decide : 2 ≤ 3) H)) hy timeAxis
  have hm := slope μ β d hx (frame_grow (by decide : 2 ≤ 3) H) (i:=timeAxis)
    (fun j hj => ((frame_along H 2) j hj).symm.trans (frame_along H 3 j hj))
  have ht (m : ℕ) : frame H m timeAxis = H*m := by simp [frame]
  have he : doubleAt (cube H) timeAxis = frame H 2 := by simp [frame,cube,doubleAt,mul_comm]
  dsimp only at hm
  rw [ht,ht] at hm
  push_cast at hm
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold gap at hl ⊢
  rw [he]
  unfold Pressure.residual
  apply le_of_mul_le_mul_right _ hp
  linarith only [hm,mul_le_mul_of_nonneg_right hl hp.le]

theorem finite (hs : 2 ≤ s) (hh : s ≤ H) (hq : 0 < q) (hu : q ≤ 1/2)
    (hsmall : small k s q)
    (hp : Plateau (Rect.logZ μ β d) k s (3*H) (q^(2*(3*H)))) :
    Real.exp (residual (Rect.logZ μ β d) H) - 1 < Real.exp (-Pressure.rate s * (2 * H)) := by
  let f := Rect.logZ μ β d
  have ht := hs.trans hh
  have hw := pressure_law μ β d k (by omega : 2 ≤ 3*H) hq hu hp.2
  have hd := seed hs (by omega : 2*s ≤ 3*H) hp.1 hq hsmall
  have he := (seed_bound hw (fun h => double hw h) hs hh hd timeAxis).1
  have hx : cube 2 ≤ cube H := fun _ => ht
  have hy : doubleAt (cube H) timeAxis ≤ cube (3*H) := by
    intro i
    simp only [doubleAt,cube,Function.update_apply]
    split <;> omega
  have hm : dropAt (corrected f k q ∘ clip (3*H)) (cube H) timeAxis =
      factor k * (gap f k (cube H) timeAxis + bump q (cube H) timeAxis) := by
    rw [← corrected_drop f k q hx]
    simp only [dropAt,Function.comp_apply,clip_eq hy,
      clip_eq (show cube H ≤ cube (3*H) from fun _ => show H ≤ 3*H by omega)]
  rw [hm] at he
  have hf := last_slope μ β d k ht hp.2
  have hy' : cube H ≤ cube (2*(3*H)) := fun _ => show H ≤ 2*(3*H) by omega
  have hl := (bump_bounds hq hu hx hy' timeAxis).1
  have hn := hp.2 _ hx hy' timeAxis
  have ha : 0 ≤ gap f k (cube H) timeAxis + bump q (cube H) timeAxis := by
    unfold f
    linarith only [hl,hn,pow_pos hq (2*(3*H))]
  have hm' := le_mul_of_one_le_left ha (show 1 ≤ factor k by linarith only [factor_large k])
  apply exp_bound (Real.exp_pos _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rate_pos hs).le) (by positivity)))
  unfold f at he hm' ha
  unfold Pressure.rate
  linarith only [he,hf,hl,hm',ha,pow_pos hq (2*(3*H))]

end Cluster
