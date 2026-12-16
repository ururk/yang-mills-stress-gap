import CountSampleBase
import CountBoundary

/-! Fixed spatial offsets on any finite set of distinct integer time slices.
The ordered Wilson limit is taken through exact lattice nodes. -/
noncomputable section
namespace Count
open WilsonCut YangMills YangMills.Wilson WilsonPair Filter Set
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {lattice : WilsonData B C} {values : PeriodPointTable C}
    {T : Hierarchy C} {o : ℕ → ℕ}

theorem spatial_limit (hf : FixedPointReturns C values) (ho : StrictMono o)
    (hc : ContinuumLimit lattice values o T) {v : C.Token} (hv : T.project v = density T)
    (x y : Bool) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun z : ℕ × ℕ => spatialMoment C v z.2 (o z.1)
      (if x then hop C z.2 (o z.1) else 0) (if y then hop C z.2 (o z.1) else 0) n)
      (atTop.curry atTop)
      (𝓝 (T.correlation none (fun _ : Fin 2 => density T)
        (pair (2*n-1) + offset (if x then 2 else 0) (if y then 2 else 0))).re) := by
  let t : Fin 2 → ℕ := fun i => if i = 1 then 2*n else 0
  let σ : Fin 2 → Bool := fun i => if i = 1 then y else x
  have ht : Function.Injective t := by
    intro i j h
    unfold t at h
    split_ifs at h <;> omega
  have he : sampled t σ = pair (2*n-1) + offset (if x then 2 else 0) (if y then 2 else 0) := by
    have haxis : timeAxis ≠ 0 := by decide
    have ht' : 2*n-1+1 = 2*n := by omega
    ext i a
    change (((if a = timeAxis then t i else if a = 0 ∧ σ i then 2 else 0):ℕ):ℝ) =
      (coordinate (2*n-1) i a:ℝ) + offset (if x then 2 else 0) (if y then 2 else 0) i a
    have hi : i = 0 ∨ i = 1 := by omega
    by_cases ha : a = timeAxis
    · subst a
      rcases hi with rfl|rfl <;> simp [t,coordinate,offset,xAt,haxis,ht']
    by_cases hb : a = 0
    · subst a
      rcases hi with rfl|rfl <;> simp [σ,coordinate,offset,xAt,ha]
    rcases hi with rfl|rfl <;> simp [coordinate,offset,xAt,ha,hb]
  have h := sampled_limit hf ho hc v ht σ
  rw [he,hv] at h
  refine h.congr ?_
  intro z
  unfold spatialMoment
  congr 2
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · have hz : tick C z.2 (o z.1) 0 = 0 := by
      rw [tick,Nat.zero_mul,Nat.cast_zero,Pi.single_zero]
    simp [σ,t,hz]
  simp [σ,t]

end Count
