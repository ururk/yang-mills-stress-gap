import CountMatrix

/-! The finite comparison on successively finer grids, with no uniform
convergence requirement in the physical dimensions or number of marks. -/
noncomputable section
namespace Count
open Thermal MeasureTheory Filter
open scoped Topology ComplexOrder

variable {I X : Type} [Fintype I] [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {K : Kernel X} {M : I → Kernel X}
    {H t n : ℕ} {q ε Q : ℝ}

omit [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X] in
theorem grid_bound (G : Grid X) (hK : Positive K) (hM : ∀ x, Symmetric (M x))
    (hn : 1 ≤ n) (h : 2*(n+2) ≤ H)
    (hq : 0 < q) (hq' : q ≤ 1) (he : 0 < ε)
    (ht : Checks H t q ε Q (fun j => loop μ G.approx (emptyWord K j))
      (fun x y j => loop μ G.approx (mixedWord K (M x) (M y) H j))) :
    Comparison n q ε (loop μ G.approx (emptyWord K H))
      (fun x y j => loop μ G.approx (mixedWord K (M x) (M y) H j))
      (fun x => loop μ G.approx (fourWord K (M x) H)) := by
  have hl := ht.time
  have hz := ht.pos
  have hu := ht.traces
  have hs := ht.spread
  simp only [G.empty_eq μ K H (by omega),G.empty_eq μ K t hl,
    G.empty_eq μ K (2*t) (by omega), mixed_eq μ G, G.four_eq μ] at hz hu hs ⊢
  exact Count.matrix_bound (M:=fun x => G.transfer μ (M x)) (G.pos μ hK)
    (fun x => G.herm μ (hM x)) hn h hq hq' he ⟨hl,ht.fits,hz,hu,ht.tail,hs⟩

theorem kernel_bound (hK : Positive K) (hM : ∀ x, Symmetric (M x))
    (hn : 1 ≤ n) (h : 2*(n+2) ≤ H)
    (hq : 0 < q) (hq' : q ≤ 1) (he : 0 < ε)
    (ht : Checks H t q ε Q (partition μ K) (mixed μ K M H)) :
    Comparison n q ε (partition μ K H) (mixed μ K M H)
      (fun x => loop μ id (fourWord K (M x) H)) := by
  obtain ⟨G,hG⟩ := grids X
  have hl := loop_limit μ (fun k => (G k).approx) (fun k => (G k).approx_measurable) hG
  let z (k j : ℕ) := loop μ (G k).approx (emptyWord K j)
  let P (k : ℕ) (x y : I) (j : ℕ) := loop μ (G k).approx (mixedWord K (M x) (M y) H j)
  let B (k : ℕ) (x : I) := loop μ (G k).approx (fourWord K (M x) H)
  have hz (j : ℕ) (_ : 0 < j) : Tendsto (fun k => z k j) atTop (𝓝 (partition μ K j)) :=
    hl (emptyWord K j)
  have hp (x y : I) (j : ℕ) : Tendsto (fun k => P k x y j) atTop (𝓝 (mixed μ K M H x y j)) :=
    hl (mixedWord K (M x) (M y) H j)
  refine limit_comparison (a:=z) (b:=B) (F:=P) (z:=partition μ K) (H:=H)
    (hz H (by omega)) hp (fun x => hl (fourWord K (M x) H)) ?_
  exact (ht.eventually hz hp).mono fun k hk => grid_bound μ (G k) hK hM hn h hq hq' he hk

theorem normalized [Nonempty I] {A : ℕ → ℝ} {B : ℝ}
    (hr : ∀ x, Represents μ K (M x) H A B)
    (hn : 1 ≤ n) (h : 2*(n+2) ≤ H) (hq : 0 < q) (hq' : q ≤ 1) (he : 0 < ε)
    (ht : Checks H t q ε Q (partition μ K) (mixed μ K M H)) :
    curvature A n ≤ 2*q^(n-1)*A 1 + ε*(B+2) := by
  obtain ⟨x⟩ := ‹Nonempty I›
  have hu := Count.kernel_bound μ (hr x).positive (fun y => (hr y).symmetric)
    hn h hq hq' he ht
  exact convert_bound (A:=fun y => mixed μ K M H y y)
    (B:=fun y => loop μ id (fourWord K (M y) H)) hn ht.pos
    (fun y j hj hj' => (hr y).pair _ hj (by omega)) (fun y => (hr y).fourth) hu

end Count
