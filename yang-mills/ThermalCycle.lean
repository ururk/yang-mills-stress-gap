import ThermalLoop

/-! Cyclic products as integrals against a product measure. The final edge of an
open path ends at a specified state. Setting this state equal to the initial
one recovers the cyclic boundary condition, including for a one-edge loop. -/

noncomputable section
namespace Thermal
open MeasureTheory

variable {X : Type} [TopologicalSpace X]

private def pathProduct {n : ℕ} (ls : List (Kernel X)) (hl : ls.length = n)
    (u : Fin n → X) (y : X) : ℂ :=
  ∏ i : Fin n, (ls[i.val]'(by omega)) (u i, Fin.snoc (α := fun _ => X) u y i.succ)

private theorem path_cons {n : ℕ} (K : Kernel X) (ls : List (Kernel X))
    (hl : ls.length = n) (x : X) (u : Fin n → X) (y : X) :
    pathProduct (n := n+1) (K::ls) (by simp [hl]) (Fin.cons x u) y =
      K (x, Fin.snoc (α := fun _ => X) u y 0) * pathProduct ls hl u y := by
  unfold pathProduct
  rw [Fin.prod_univ_succ]
  simp only [← Fin.cons_snoc_eq_snoc_cons, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]

private theorem path_continuous {n : ℕ} (ls : List (Kernel X)) (hl : ls.length = n)
    (y : X) : Continuous (fun u => pathProduct ls hl u y) := by
  unfold pathProduct
  exact continuous_finsetProd _ fun i _ =>
    (ls[i.val]'(by omega)).continuous.comp ((continuous_apply i).prodMk
      ((continuous_apply i.succ).comp
        (Continuous.finSnoc (A := fun _ => X) continuous_id continuous_const)))

omit [TopologicalSpace X] in
private theorem close_path {n : ℕ} (u : Fin (n+1) → X) (i : Fin (n+1)) :
    Fin.snoc (α := fun _ => X) u (u 0) i.succ = u (i+1) := by
  cases i using Fin.lastCases with
  | last => rw [Fin.succ_last, Fin.snoc_last, Fin.last_add_one]
  | cast i =>
    have hi : i.castSucc + 1 = i.succ :=
      Fin.ext (Fin.val_add_one_of_lt (Fin.castSucc_lt_last i))
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, hi]

variable [MeasurableSpace X] [TopologicalSpace.MetrizableSpace X]
  [CompactSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem integral_cons {n : ℕ} (f : (Fin (n+1) → X) → ℂ) (hf : Continuous f) :
    (∫ u, f u ∂Measure.pi (fun _ => μ)) =
      ∫ x, ∫ u : Fin n → X, f (Fin.cons x u) ∂Measure.pi (fun _ => μ) ∂μ := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let g (p : X × (Fin n → X)) := f (Fin.cons p.1 p.2)
  have hg : Continuous g :=
    hf.comp (Continuous.finCons (A := fun _ => X) continuous_fst continuous_snd)
  calc
    _ = ∫ p, g p ∂μ.prod (Measure.pi fun _ => μ) := by
      rw [← (measurePreserving_piFinSuccAbove (n := n) (α := fun _ => X)
        (fun _ => μ) 0).symm.integral_comp' f]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq, g]
    _ = _ := integral_prod g (hg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private theorem chain_integral (K : Kernel X) (ls : List (Kernel X))
    {n : ℕ} (hl : ls.length = n) (x y : X) :
    chain μ id K ls x y =
      ∫ u : Fin n → X, pathProduct (n := n+1) (K::ls) (by simp [hl])
        (Fin.cons x u) y ∂Measure.pi (fun _ => μ) := by
  induction ls generalizing n K x with
  | nil =>
    subst n
    simp only [path_cons K [] rfl]
    simp [pathProduct, Fin.snoc_zero]
  | cons L ls ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      have ht : ls.length = n := by simpa using hl
      rw [chain_cons, integral_cons μ (n := n)]
      case hf =>
        exact (path_continuous (n := n+1+1) (K::L::ls) (by simp [ht]) y).comp
          (Continuous.finCons (A := fun _ => X) continuous_const continuous_id)
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [id_eq, path_cons K (L::ls) hl, Fin.snoc_apply_zero, Fin.cons_zero,
        ih L ht z, integral_const_mul]

theorem cycle_integral (ls : List (Kernel X)) {H : ℕ} [NeZero H] (hlen : ls.length = H) :
    loop μ id ls =
      (∫ u : Fin H → X, ∏ i : Fin H, (ls[i.val]'(by omega)) (u i, u (i+1))
        ∂Measure.pi (fun _ => μ)).re := by
  cases H with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    cases ls with
    | nil => simp at hlen
    | cons K ls =>
      have ht : ls.length = n := by simpa using hlen
      unfold loop cycle
      apply congrArg Complex.re
      rw [integral_cons μ (n := n)]
      case hf =>
        exact continuous_finsetProd _ fun i _ =>
          ((K::ls)[i.val]'(by omega)).continuous.comp
            ((continuous_apply i).prodMk (continuous_apply (i+1)))
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [chain_integral μ K ls ht]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      unfold pathProduct
      exact Finset.prod_congr rfl fun i _ => by
        rw [← close_path (Fin.cons x u) i, Fin.cons_zero]

end Thermal
