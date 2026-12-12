import Mathlib

/-! Pressure per two-unit cell on a rectangular four-torus.
The argument of each coordinate is half the corresponding physical side.
Only boxes with all entries at least two are needed. -/
noncomputable section
namespace Pressure

abbrev Box := Fin 4 → ℕ

def cube (n : ℕ) : Box := fun _ => n

def vol (x : Box) : ℝ := ∏ i, (x i : ℝ)

def doubleAt (x : Box) (i : Fin 4) : Box := Function.update x i (2 * x i)

def dropAt (p : Box → ℝ) (x : Box) (i : Fin 4) : ℝ :=
  2 * vol x * (p x - p (doubleAt x i))

def delta (p : Box → ℝ) (t : ℕ) : ℝ :=
  16 * (t : ℝ)^4 * (p (cube t) - p (cube (2*t)))

structure Law (p : Box → ℝ) : Prop where
  mono : ∀ {x y : Box}, cube 2 ≤ x → x ≤ y → p y ≤ p x
  square : ∀ {x : Box} (i : Fin 4), cube 2 ≤ x → dropAt p x i ≤ 1/10 →
    dropAt p (doubleAt x i) i ≤ 2 * (dropAt p x i)^2

end Pressure
