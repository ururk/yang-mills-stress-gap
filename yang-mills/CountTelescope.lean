import CountAxis
import CountRing

/-! After exchanging the first spatial and temporal axes, every
noncontact point is bounded by a second difference along the other axis. -/
noncomputable section
namespace Count
open Thermal WilsonCut YangMills

variable {H : ℕ}

theorem mixed_lap (F : ZMod H → ℕ → ℝ) (u : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (he : ∀ n j : ℕ, F n j = u j n)
    (hb : ∀ j n, 1 ≤ n → n+3 ≤ H → |curvature (u j) n| ≤ curvature a n)
    (n : ℕ) (hn : 1 ≤ n) (hH : n+3 ≤ H) :
    |lap (fun k => curvature (F k) 1) ((n+1:ℕ):ZMod H)| ≤
      curvature (fun j => 4*a j) n := by
  have hu : lap (fun k => curvature (F k) 1) ((n+1:ℕ):ZMod H) =
      -(curvature (u 1) n - curvature (u 2) n -
        (curvature (u 2) n - curvature (u 3) n)) := by
    rw [lap,show ((n+1:ℕ):ZMod H)+1 = ((n+2:ℕ):ZMod H) by rw [Nat.cast_succ (n+1)],
      show ((n+1:ℕ):ZMod H)-1 = (n:ZMod H) by rw [Nat.cast_succ,add_sub_cancel_right]]
    simp only [curvature,he]
    norm_num
    ring
  have hv : curvature (fun j => 4*a j) n = 4*curvature a n := by unfold curvature; ring
  rw [hu,hv,abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hb 1 n hn hH)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hb 2 n hn hH)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hb 3 n hn hH)
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem linear [NeZero H] (hH : 6 ≤ H) (F : ZMod H → ℕ → ℝ)
    (u : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (P : ZMod H → ZMod H → ℕ → ℝ)
    (he : ∀ n j : ℕ, F n j = u j n)
    (hb : ∀ j n, 1 ≤ n → n+3 ≤ H → |curvature (u j) n| ≤ curvature a n)
    (ha : a (H-1) = a 1) (ha' : a (H-2) = a 2)
    (hv : ∀ x y, signal P x y = lap (fun k => curvature (F k) 1) (y-x))
    {D : ℝ} (hd : ∀ x, |lap (fun k => curvature (F k) 1) x| ≤ D) :
    mass (signal P) ≤ (H:ℝ)*(3*D + 8*(a 1 - a 2))^2 := by
  simp only [mass,hv]
  refine mass_endpoints (by omega) (lap (fun k => curvature (F k) 1))
    (fun j => 4*a j) hd ?_ (mixed_lap F u a he hb)
  rw [ha,ha']
  exact le_of_eq (by ring)

end Count
