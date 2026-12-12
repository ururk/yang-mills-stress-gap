import ThermalConvex

/-! Replacing a transfer by the constant kernel opens a periodic chain.
Two opposite cuts separate two identical chains. -/
noncomputable section
namespace Seam
open Thermal MeasureTheory Filter
open scoped Topology ComplexOrder

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def opened (μ : Measure X) (K : Kernel X) (n : ℕ) :=
  loop μ id (List.replicate (n-1) K ++ [(1 : Kernel X)])

def twice (μ : Measure X) (K : Kernel X) (h : ℕ) :=
  loop μ id ((List.replicate (h-1) K ++ [(1 : Kernel X)]) ++
    (List.replicate (h-1) K ++ [(1 : Kernel X)]))

def approx (μ : Measure X) (r : X → X) (K : Kernel X) (n : ℕ) :=
  loop μ r (List.replicate (n-1) K ++ [(1 : Kernel X)])

theorem grid (μ : Measure X) [IsProbabilityMeasure μ] (G : Grid X) (K : Kernel X) (n : ℕ) :
    approx μ G.approx K n =
      (Matrix.trace ((G.transfer μ K)^(n-1) * G.transfer μ (1 : Kernel X))).re := by
  unfold approx
  rw [G.loop_eq μ _ (by simp)]
  simp

theorem transfer_one (μ : Measure X) (G : Grid X) :
    G.transfer μ (1 : Kernel X) =
      Matrix.vecMulVec (fun i => (Real.sqrt (G.mass μ i) : ℂ))
        (fun i => (Real.sqrt (G.mass μ i) : ℂ)) := by
  ext i j
  simp [Grid.transfer, Grid.root, Grid.link, Matrix.diagonal_conjTranspose, Matrix.vecMulVec_apply]

private theorem rank_one {ι : Type} [Fintype ι] {A J : Matrix ι ι ℂ}
    (ha : A.IsHermitian) (hj : J.IsHermitian) (v : ι → ℂ) (he : J = Matrix.vecMulVec v v) :
    (Matrix.trace (A * J * (A * J))).re = (Matrix.trace (A * J)).re^2 := by
  have him : (Matrix.trace (A * J)).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star (Matrix.trace (A * J)) = _
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hj.eq, ha.eq, Matrix.trace_mul_comm]
  have h : Matrix.trace (A * J * (A * J)) = Matrix.trace (A * J) * Matrix.trace (A * J) := by
    rw [he, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
      Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm v]
  rw [h, Complex.mul_re, him, zero_mul, sub_zero, sq]

theorem square [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {K : Kernel X} (hk : Positive K) (h : ℕ) :
    twice μ K h = (opened μ K h)^2 := by
  obtain ⟨G, hG⟩ := grids X
  have hl := loop_limit μ (fun k => (G k).approx) (fun k => (G k).approx_measurable) hG
  let W := List.replicate (h-1) K ++ [(1 : Kernel X)]
  apply tendsto_nhds_unique (hl (W ++ W))
  apply ((hl W).pow 2).congr
  intro k
  change (approx μ (G k).approx K h)^2 = loop μ (G k).approx (W ++ W)
  rw [grid, (G k).loop_eq μ _ (by simp [W])]
  simp only [W, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact (rank_one (((G k).pos μ hk).isHermitian.pow (h-1))
    ((G k).herm μ (K := (1 : Kernel X)) (by intro x y; simp))
    _ (transfer_one μ (G k))).symm

end Seam
