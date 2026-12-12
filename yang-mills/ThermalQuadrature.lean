import ThermalGrid
import ThermalChain

/-! Finite-rank approximation of a product of marked and unmarked transfer
kernels. Using square roots of cell masses preserves Hermitian symmetry. -/
noncomputable section
namespace Thermal
open MeasureTheory Matrix Filter
open scoped Topology ComplexOrder
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def Positive (K : Kernel X) : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ι → X), (Matrix.of fun i j => K (x i,x j)).PosSemidef

def Symmetric (K : Kernel X) : Prop := ∀ x y, star (K (y,x)) = K (x,y)

namespace Grid
variable (G : Grid X) (μ : Measure X)

def link (K : Kernel X) : Matrix G.ι G.ι ℂ :=
  Matrix.of fun i j => K (G.site i,G.site j)

def root : Matrix G.ι G.ι ℂ :=
  Matrix.diagonal fun i => (Real.sqrt (G.mass μ i) : ℂ)

def massMatrix : Matrix G.ι G.ι ℂ :=
  Matrix.diagonal fun i => (G.mass μ i : ℂ)

def transfer (K : Kernel X) : Matrix G.ι G.ι ℂ :=
  (G.root μ)ᴴ * G.link K * G.root μ

theorem pos {K : Kernel X} (hK : Positive K) : (G.transfer μ K).PosSemidef :=
  (hK G.ι G.site).conjTranspose_mul_mul_same _

theorem herm {K : Kernel X} (hK : Symmetric K) : (G.transfer μ K).IsHermitian := by
  have hl : (G.link K)ᴴ = G.link K := by
    ext i j
    exact hK _ _
  unfold transfer IsHermitian
  rw [conjTranspose_mul,conjTranspose_mul,hl,conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [TopologicalSpace X] in
theorem root_sq : G.root μ * (G.root μ)ᴴ = G.massMatrix μ := by
  unfold root massMatrix
  rw [diagonal_conjTranspose,diagonal_mul_diagonal]
  congr 1
  ext i : 1
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (G.mass_nonneg μ i)]

def packet (K : Kernel X) (ls : List (Kernel X)) : Matrix G.ι G.ι ℂ :=
  G.link K * (ls.map (fun L => G.massMatrix μ * G.link L)).prod

theorem packet_cons (K L : Kernel X) (ls : List (Kernel X)) :
    G.packet μ K (L::ls) = G.link K * G.massMatrix μ * G.packet μ L ls := by
  simp [packet, Matrix.mul_assoc]

theorem chain_eq [IsProbabilityMeasure μ] (K : Kernel X) (ls : List (Kernel X)) (x y : X) :
    chain μ (fun z => G.site (G.cell z)) K ls x y =
      G.packet μ K ls (G.cell x) (G.cell y) := by
  induction ls generalizing K x with
  | nil => simp [packet,link]
  | cons L ls ih =>
    rw [chain_cons,G.packet_cons]
    simp_rw [ih]
    rw [G.integral μ (fun i => K (G.site (G.cell x), G.site i) *
      G.packet μ L ls i (G.cell y)), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [massMatrix, Matrix.mul_diagonal]
    simp only [link, of_apply]
    ring

theorem packet_eq (K : Kernel X) (ls : List (Kernel X)) :
    ((K::ls).map (G.transfer μ)).prod =
      (G.root μ)ᴴ * G.packet μ K ls * G.root μ := by
  induction ls generalizing K with
  | nil => simp [packet,transfer]
  | cons L ls ih =>
    rw [List.map_cons,List.prod_cons,ih,G.packet_cons,transfer]
    conv_rhs => rw [← G.root_sq μ]
    simp only [Matrix.mul_assoc]

theorem cycle_eq [IsProbabilityMeasure μ] (K : Kernel X) (ls : List (Kernel X)) :
    cycle μ (fun z => G.site (G.cell z)) K ls =
      Matrix.trace ((K::ls).map (G.transfer μ)).prod := by
  unfold cycle
  simp_rw [G.chain_eq]
  rw [G.integral μ (fun i => G.packet μ K ls i i), G.packet_eq, Matrix.trace_mul_cycle,
    G.root_sq μ]
  simp [Matrix.trace, Matrix.diag, massMatrix]

end Grid
end Thermal
