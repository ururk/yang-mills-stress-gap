import PressureDouble
import PressureDecay
import RectBridge

/-! From a fixed test on two cubes to a bound on the log ratio at any
larger period, at a single lattice spacing and coupling. -/
noncomputable section
namespace Pressure
open YangMills (GaugeGroup timeAxis)
open MeasureTheory Real

def frame (H k : ℕ) : Box := Function.update (cube H) timeAxis (H*k)

def residual (f : Box → ℝ) (H : ℕ) :=
  f (cube H) - 2*f (frame H 2) + f (frame H 3)

def test (f : Box → ℝ) (s : ℕ) := 16*f (cube s) - f (cube (2*s))

def rate (s : ℕ) : ℝ := log 2 / (4 * s)

lemma rate_pos {s : ℕ} (hs : 2 ≤ s) : 0 < rate s := by
  have h : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

lemma frame_along (H k : ℕ) : Along (cube H) (frame H k) timeAxis := by
  intro j h
  simp [frame,h]

lemma frame_vol (H k : ℕ) : vol (frame H k) = k * vol (cube H) := by
  simp [vol,frame,cube,Fin.prod_univ_four,Function.update_apply,timeAxis]
  ring

lemma frame_grow {k l : ℕ} (hk : k ≤ l) (H : ℕ) : frame H k ≤ frame H l := by
  intro j
  simp only [frame,Function.update_apply]
  split
  · exact Nat.mul_le_mul_left _ hk
  exact le_rfl

lemma frame_start {k : ℕ} (hk : 1 ≤ k) (H : ℕ) : cube H ≤ frame H k := by
  intro j
  simp only [frame,cube,Function.update_apply]
  split
  · exact Nat.le_mul_of_pos_right _ hk
  exact le_rfl

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) (d : ℕ+)

theorem measured_double {t : ℕ} (ht : 2 ≤ t) (hs : test (Rect.logZ μ β d) t ≤ 1/1000) :
    test (Rect.logZ μ β d) (2*t) ≤ 480 * (test (Rect.logZ μ β d) t)^2 := by
  unfold test at *
  rw [← cube_delta _ (by omega : 2 ≤ 2*t), ← cube_delta _ ht]
  exact double (Rect.pressure_law μ β d) ht (by rw [cube_delta _ ht]; exact hs)

theorem finite_seed {s H : ℕ} (hs : 2 ≤ s) (hH : s ≤ H)
    (hu : test (Rect.logZ μ β d) s ≤ 1/1000) :
    4 * residual (Rect.logZ μ β d) H < exp (-rate s * (2 * H)) := by
  let f := Rect.logZ μ β d
  have hx : cube 2 ≤ cube H := fun _ => hs.trans hH
  have hp := Rect.pressure_law μ β d
  have ht : delta (normalized f) s ≤ 1/1000 := by rw [cube_delta _ hs]; exact hu
  have he := (seed_bound hp (fun h => double hp h) hs hH ht timeAxis).1
  have h2 : doubleAt (cube H) timeAxis = frame H 2 := by simp [frame,doubleAt,cube,mul_comm]
  rw [normalized_drop _ hx,h2] at he
  have hm : f (frame H 3) * ((frame H 2 timeAxis : ℕ) : ℝ) ≤
      f (frame H 2) * ((frame H 3 timeAxis : ℕ) : ℝ) :=
    Rect.monotone_axis μ β d (hx.trans (frame_start (by decide : 1 ≤ 2) H))
      (frame_grow (by decide : 2 ≤ 3) H) (i := timeAxis)
      (fun j h => ((frame_along H 2) j h).symm.trans (frame_along H 3 j h))
  have time (n) : frame H n timeAxis = H*n := by simp [frame]
  rw [time,time] at hm
  push_cast at hm
  have hc : 2*f (frame H 3) ≤ 3*f (frame H 2) := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast (by omega : 0 < H) : 0 < (H:ℝ))
    linarith
  change 4 * (f (cube H) - 2*f (frame H 2) + f (frame H 3)) < _
  unfold rate
  change 2 * (2*f (cube H) - f (frame H 2)) < _ at he
  linarith

end Pressure
