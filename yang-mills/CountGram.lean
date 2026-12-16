import ThermalMatrix

/-! A finite Gram bound for the mass in a block of matrix entries.
Use two real coordinates per complex entry and retain only the
corresponding diagonal terms of the transposed Gram sum. -/
noncomputable section
namespace Count
open Finset

variable {ι X : Type} [Fintype ι] [Fintype X]

def cross (M : X → Matrix ι ι ℂ) (f : ι → ι → ℝ) (x y : X) : ℝ :=
  ∑ i, ∑ j, ((M x i j) * star (M y i j)).re * f i j

private theorem switch (v : X → ι → ℝ) :
    (∑ x, ∑ y, (∑ i, v x i * v y i)^2) =
      ∑ i, ∑ j, (∑ x, v x i * v x j)^2 := by
  simp only [sq, sum_mul_sum]
  calc
    _ = ∑ x, ∑ i, ∑ j, ∑ y, v x i * v y i * (v x j * v y j) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, ∑ j, ∑ x, ∑ y, v x i * v y i * (v x j * v y j) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      ring

private theorem real_bound (D : Finset ι) (v : X → ι → ℝ) :
    (∑ x, ∑ i ∈ D, v x i * v x i)^2 ≤
      (D.card:ℝ) * ∑ x, ∑ y, (∑ i, v x i * v y i)^2 := by
  rw [sum_comm, switch]
  refine (sq_sum_le_card_mul_sum_sq (s:=D) (f:=fun i => ∑ x, v x i * v x i)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun _ _ _ => sq_nonneg _)).trans ?_
  exact sum_le_sum fun i _ => single_le_sum (f:=fun j => (∑ x, v x i * v x j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

private def coord (M : X → Matrix ι ι ℂ) (f : ι → ι → ℝ) (x : X)
    (p : (ι × ι) × Bool) : ℝ :=
  let z := M x p.1.1 p.1.2
  (if p.2 then z.re else z.im) * Real.sqrt (f p.1.1 p.1.2)

omit [Fintype ι] [Fintype X] in
private theorem dot (S : Finset ι) (M : X → Matrix ι ι ℂ) (f : ι → ι → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (x y : X) :
    (∑ p ∈ (S ×ˢ S) ×ˢ (univ : Finset Bool), coord M f x p * coord M f y p) =
      ∑ i ∈ S, ∑ j ∈ S, (M x i j * star (M y i j)).re * f i j := by
  rw [sum_product, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_bool, coord, if_true, Bool.false_eq_true, if_false,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linear_combination
    ((M x i j).re * (M y i j).re + (M x i j).im * (M y i j).im) * Real.sq_sqrt (hf i j)

theorem gram (S : Finset ι) (M : X → Matrix ι ι ℂ) (f : ι → ι → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) :
    (∑ x, ∑ i ∈ S, ∑ j ∈ S, Thermal.weights (M x) i j * f i j)^2 ≤
      2 * (S.card:ℝ)^2 * ∑ x, ∑ y, (cross M f x y)^2 := by
  have he (x y : X) : (∑ p, coord M f x p * coord M f y p) = cross M f x y := by
    simpa only [univ_product_univ, cross] using dot univ M f hf x y
  have hc : (((S ×ˢ S) ×ˢ (univ : Finset Bool)).card:ℝ) = 2 * (S.card:ℝ)^2 := by
    simp only [card_product, card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have h := real_bound ((S ×ˢ S) ×ˢ (univ : Finset Bool)) (coord M f)
  rw [hc] at h
  simp only [dot S M f hf, he, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at h
  exact h

end Count
