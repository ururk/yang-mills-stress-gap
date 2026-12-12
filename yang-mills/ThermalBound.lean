import ThermalData
import ThermalPoint
import ThermalRows

/-! Derive fixed-order correlation bounds from the three empty traces
and just one marked fourth moment at fixed separations. -/
noncomputable section
namespace Thermal
variable {ι : Type*} [Fintype ι]

theorem estimate (a : ι → ℝ) (w : ι → ι → ℝ) {H n : ℕ}
    (hn : 1 ≤ n) (h : 2*(n+2) ≤ H) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    {q Z Y U : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hz : 0 < Z) (hy : 0 < Y) (eZ : ∑ i, (a i)^H = Z)
    (eY : ∑ i, ((a i)^H)^2 = Y) (eU : ∑ i, ((a i)^H)^3 = U)
    (ht : Z*U ≤ (1+(q^H)^4)*Y^2) :
    curvature (pair H a w) n ≤ 2 * q^(n-1) * pair H a w 1 + q^H * (cost H a w + Z) := by
  have hr := rows a (fun i => ∑ j, w i j) (by omega : 4 ≤ H) ha hq hz hy eZ eY eU ht
  let f (i : ι) := a i ^ (H-2)
  let g (i : ι) := f i * |a i ^ H / (Y/Z) - 1|
  apply le_of_mul_le_mul_left _ (pow_pos hq H)
  rw [curvature_pair a w hn h]
  calc
    _ ≤ q^H * q^(n-1) * (∑ i, ∑ j, w i j * (f i + f j)) +
        ∑ i, ∑ j, w i j * (g i + g j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm (q^H) (w i j), mul_left_comm (q^H * q^(n-1)) (w i j), ← mul_add]
      exact mul_le_mul_of_nonneg_left (point hn h hq hq' (div_pos hy hz) (ha i) (ha j)) (hw i j)
    _ ≤ _ := by
      rw [sum_symm w hs f,sum_symm w hs g,initial]
      unfold cost
      unfold g f
      linarith only [hr]

/-- A finite set of transfer data. Z, Y, U are unmarked traces at
lengths H, 2H, 3H. A and B are normalized by the *same* Z. -/
def Table (H : ℕ) (Z Y U : ℝ) (A : ℕ → ℝ) (B : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ) (w : ι → ι → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j = w j i) ∧
    (∑ i, (a i)^H = Z) ∧ (∑ i, ((a i)^H)^2 = Y) ∧ (∑ i, ((a i)^H)^3 = U) ∧
    (∀ n, pair H a w n = Z * A n) ∧ cost H a w ≤ Z * B

theorem Table.bound {H n : ℕ} {q Z Y U B : ℝ} {A : ℕ → ℝ}
    (t : Table H Z Y U A B) (hn : 1 ≤ n) (h : 2*(n+2) ≤ H)
    (hq : 0 < q) (hq' : q ≤ 1) (hz : 0 < Z) (hy : 0 < Y)
    (ht : Z*U ≤ (1+(q^H)^4)*Y^2) :
    curvature A n ≤ 2 * q^(n-1) * A 1 + q^H * (B+1) := by
  obtain ⟨ι,fin,a,w,ha,hw,hs,eZ,eY,eU,hA,hB⟩ := t
  have h₁ := estimate a w hn h ha hw hs hq hq' hz hy eZ eY eU ht
  have h₂ := mul_le_mul_of_nonneg_left hB (pow_pos hq H).le
  apply le_of_mul_le_mul_left _ hz
  unfold curvature at *
  simp only [hA] at h₁
  linarith only [h₁,h₂]

end Thermal
