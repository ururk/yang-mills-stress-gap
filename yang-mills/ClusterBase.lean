import ClusterClip
import ClusterLog

/-! The offset log k removes a possible multiplicity. A small positive
term per axis compensates finite-size errors in the multiplicity bound. -/
noncomputable section
namespace Cluster
open Pressure

def gap (f : Box → ℝ) (k : ℕ+) (x : Box) (i : Fin 4) :=
  2 * f x - f (doubleAt x i) - Real.log (k.val:ℝ)

def Floor (f : Box → ℝ) (k : ℕ+) (b : ℕ) (ε : ℝ) : Prop :=
  ∀ x : Box, cube 2 ≤ x → x ≤ cube (2*b) → ∀ i : Fin 4, -ε ≤ gap f k x i

def pad (q : ℝ) (x : Box) := ∑ i, q^(x i)

def corrected (f : Box → ℝ) (k : ℕ+) (q : ℝ) (x : Box) :=
  factor k * ((f x - Real.log (k.val:ℝ)) / vol x + pad q x)

def Start (f : Box → ℝ) (k : ℕ+) (s : ℕ) : Prop :=
  factor k * (test f s - 15 * Real.log (k.val:ℝ)) ≤ 1/2000

def Plateau (f : Box → ℝ) (k : ℕ+) (s b : ℕ) (ε : ℝ) : Prop :=
  Start f k s ∧ Floor f k b ε

end Cluster
