import CountBase
import CountMixed

/-! Tests by short traces and the second-difference Gram matrix.
Use a common cutoff approximation for all of the marked cycles. -/
noncomputable section
namespace Count
open Thermal MeasureTheory Filter
open scoped Topology

variable {I : Type} [Fintype I]

def signal (P : I → I → ℕ → ℝ) (x y : I) := curvature (P x y) 1

structure Checks (H t : ℕ) (q ε Q : ℝ) (z : ℕ → ℝ) (P : I → I → ℕ → ℝ) : Prop where
  time : 0 < t
  fits : 2*t ≤ H
  pos : 0 < z H
  traces : (z t)^2 < Q * z (2*t)
  tail : Q * q^(H-2*t) ≤ ε^2
  spread : 8 * Q^2 * mass (signal P) < (ε * size I * z H * q^(4*t))^2

def Comparison (n : ℕ) (q ε Z : ℝ) (P : I → I → ℕ → ℝ) (B : I → ℝ) : Prop :=
  (∑ x, curvature (P x x) n) ≤ 2*q^(n-1)*(∑ x, P x x 1) +
    ε * ((∑ x, B x) + 2 * size I * Z)

variable {H t n : ℕ} {q ε Q : ℝ} {z : ℕ → ℝ} {P : I → I → ℕ → ℝ} {B : I → ℝ}
    {J : Type} {l : Filter J} {a : J → ℕ → ℝ}
    {F : J → I → I → ℕ → ℝ} {b : J → I → ℝ}

theorem Checks.eventually (h : Checks H t q ε Q z P)
    (hz : ∀ j, 0 < j → Tendsto (fun k => a k j) l (𝓝 (z j)))
    (hp : ∀ x y j, Tendsto (fun k => F k x y j) l (𝓝 (P x y j))) :
    ∀ᶠ k in l, Checks H t q ε Q (a k) (F k) := by
  have ht := h.time
  have hh : 0 < H := by have := h.fits; omega
  have hs (x y) : Tendsto (fun k => signal (F k) x y) l (𝓝 (signal P x y)) :=
    ((hp x y 1).sub (hp x y 2)).sub ((hp x y 2).sub (hp x y 3))
  have hm : Tendsto (fun k => mass (signal (F k))) l (𝓝 (mass (signal P))) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => (hs x y).pow 2
  have hZ := hz H hh
  have hu := ((hz t ht).pow 2).eventually_lt ((hz (2*t) (by omega)).const_mul Q) h.traces
  have hv := (hm.const_mul (8 * Q^2)).eventually_lt
    (((hZ.const_mul (ε * size I)).mul_const (q^(4*t))).pow 2) h.spread
  filter_upwards [hu,hv,hZ.eventually (lt_mem_nhds h.pos)] with k hk hl hg
  exact ⟨ht,h.fits,hg,hk,h.tail,hl⟩

theorem limit_comparison [l.NeBot]
    (hz : Tendsto (fun k => a k H) l (𝓝 (z H)))
    (hp : ∀ x y j, Tendsto (fun k => F k x y j) l (𝓝 (P x y j)))
    (hb : ∀ x, Tendsto (fun k => b k x) l (𝓝 (B x)))
    (h : ∀ᶠ k in l, Comparison n q ε (a k H) (F k) (b k)) :
    Comparison n q ε (z H) P B := by
  have hs (x) : Tendsto (fun k => curvature (F k x x) n) l (𝓝 (curvature (P x x) n)) :=
    ((hp x x n).sub (hp x x (n+1))).sub ((hp x x (n+1)).sub (hp x x (n+2)))
  exact le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun x _ => hs x)
    (((tendsto_finsetSum _ fun x _ => hp x x 1).const_mul (2*q^(n-1))).add
      (((tendsto_finsetSum _ fun x _ => hb x).add (hz.const_mul (2 * size I))).const_mul ε)) h

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

def mixed (K : Kernel X) (M : I → Kernel X) (H : ℕ) (x y : I) (j : ℕ) :=
  loop μ id (mixedWord K (M x) (M y) H j)

end Count
