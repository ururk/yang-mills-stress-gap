import ThermalKernel

/-! A scalar comparison between the dimension allowed by a short trace
and the number of independent directions in a family of marked pairs. -/
noncomputable section
namespace Count
open Thermal

variable {X : Type} [Fintype X]

def size (X : Type) [Fintype X] := (Fintype.card X:ℝ)

def mass (G : X → X → ℝ) := ∑ x, ∑ y, (G x y)^2

theorem absorb {m u R ε Z Q v g : ℝ} (hm : 0 ≤ m) (hu : 0 < u) (hr : 0 ≤ R)
    (he : 0 < ε) (hz : 0 < Z) (hg : 0 ≤ g)
    (hc : m * u ≤ Q) (hv : v^2 ≤ 2 * m^2 * g)
    (hs : 8 * Q^2 * g ≤ (ε * R * Z * u)^2) :
    2*v ≤ ε * R * Z := by
  have hh := pow_le_pow_left₀ (mul_nonneg hm hu.le) hc 2
  have h : (2*v*u)^2 ≤ (ε*R*Z*u)^2 := by
    calc
      _ = 4 * u^2 * v^2 := by ring
      _ ≤ 4 * u^2 * (2*m^2*g) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 8 * (m*u)^2 * g := by ring
      _ ≤ 8 * Q^2 * g := by gcongr
      _ ≤ _ := hs
  exact le_of_mul_le_mul_right (le_of_sq_le_sq h (by positivity)) hu

theorem collect {A : X → ℕ → ℝ} {B V : X → ℝ} {n : ℕ} {q ε Z : ℝ}
    (h : ∀ x, curvature (A x) n ≤ 2*q^(n-1)*A x 1 + ε*(B x + Z) + 2*V x)
    (hv : 2*(∑ x, V x) ≤ ε * size X * Z) :
    (∑ x, curvature (A x) n) ≤ 2*q^(n-1)*(∑ x, A x 1) +
      ε * ((∑ x, B x) + 2 * size X * Z) := by
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => h x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hl
  unfold size at hv ⊢
  linarith only [hv,hl]

theorem convert_bound [Nonempty X] {A : X → ℕ → ℝ} {B : X → ℝ} {n : ℕ} {q ε Z b : ℝ}
    {a : ℕ → ℝ} (hn : 1 ≤ n) (hz : 0 < Z)
    (ha : ∀ x j, 1 ≤ j → j ≤ n+2 → A x j = Z*a j)
    (hb : ∀ x, B x = Z*b)
    (h : (∑ x, curvature (A x) n) ≤ 2*q^(n-1)*(∑ x, A x 1) +
      ε * ((∑ x, B x) + 2 * size X * Z)) :
    curvature a n ≤ 2*q^(n-1)*a 1 + ε * (b + 2) := by
  have hp : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu (x : X) : curvature (A x) n = Z * curvature a n := by
    rw [curvature,ha x n hn (by omega),ha x _ (by omega) (by omega),
      ha x (n+2) (by omega) (by omega),curvature]
    ring
  simp only [hu, fun x => ha x 1 le_rfl (by omega), hb, Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,size] at h
  apply le_of_mul_le_mul_left _ (mul_pos hp hz)
  linarith only [h]

end Count
