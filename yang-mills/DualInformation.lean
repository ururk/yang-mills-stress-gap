import CountTwoBoxes
import SlicePressure
import SlicePhysical

/-! The two-step pressure difference is controlled by the mutual
information of opposite sections of the shorter rectangle. -/
noncomputable section
namespace Count
open Thermal YangMills WilsonStrip MeasureTheory
open scoped WilsonCut ComplexOrder

variable {g : GaugeGroup}

private theorem kernel_info {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {K : Thermal.Kernel X}
    (hs : Symmetric K) (hp : ∀ x y, 0 < K (x,y))
    (h₂ : 0 < partition μ K 2) (h₄ : 0 < partition μ K 4) :
    2 * Real.log (partition μ K 2) - Real.log (partition μ K 4) ≤
      2 * Slice.info μ (Slice.wave μ K) := by
  have hv := Slice.wave_state μ hs hp h₂
  have ha := Real.log_le_log (pow_pos (Slice.affinity_pos hv) 4) (Slice.sandwich hv).2.2.1
  rw [Slice.wave_purity μ hs hp h₂,Real.log_div h₄.ne' (pow_pos h₂ 2).ne',
    Real.log_pow,Real.log_pow] at ha
  push_cast at ha
  linarith only [ha,Slice.log_affinity hv]

def pairInfo (C : WilsonFamily g) (N p H k : ℕ) : ℝ :=
  let _ := C.probability
  let d : ℕ+ := ⟨max k 1,by omega⟩
  let l := box (C.denominator N) H (2*k)
  let μ := Rect.prior g l C.haar
  Slice.info μ (Slice.wave μ (Rect.axisKernel C.haar (C.beta N p) (d*C.denominator N) l))

theorem info_ratio (C : WilsonFamily g) (N p : ℕ) {H k : ℕ}
    (hp : (C.period p).val = 2*H) (hk : 0 < k) (h4 : 4*k ≤ H) :
    2 * Real.log (Z C N p (2*k)) - Real.log (Z C N p (2*(2*k))) ≤
      2 * pairInfo C N p H k := by
  let _ := C.probability
  let _ := C.invariantHaar
  let D := C.denominator N
  let d : ℕ+ := ⟨max k 1,by omega⟩
  let l := box D H (2*k)
  let m := box D H (2*(2*k))
  let μ := Rect.prior g l C.haar
  let β := C.beta N p
  let K := Rect.axisKernel C.haar β (d*D) l
  have hd : d.val = k := max_eq_left hk
  have hl : (l timeAxis).val = 2*2*(d*D).val := by
    rw [box_time D H (by omega : 1 ≤ 2*k),PNat.mul_coe,hd]
    ring
  have hm : (m timeAxis).val = 2*4*(d*D).val := by
    rw [box_time D H (by omega : 1 ≤ 2*(2*k)),PNat.mul_coe,hd]
    ring
  have hs : Rect.Parallel l m := by
    intro a ha
    apply Subtype.ext
    simp [l,m,box,Rect.sizes,ha]
  have hle : l ≤ m := by
    intro a
    by_cases ha : a = timeAxis
    · subst a
      change (l timeAxis).val ≤ (m timeAxis).val
      rw [hl,hm]
      omega
    exact (hs a ha).le
  have hlt : (d*D).val < (l timeAxis).val := by
    rw [hl]
    exact lt_mul_of_one_lt_left (d*D).property (by decide)
  have h₂ : partition μ K 2 = Rect.normalizer C.haar l β :=
    Rect.partition_eq C.haar _ (d*D).property hl le_rfl β
  have h₄ : partition μ K 4 = Rect.normalizer C.haar m β :=
    (Rect.partition_extend C.haar hle hs hlt β 4 (by decide)).symm.trans
      (Rect.partition_eq C.haar _ (d*D).property hm (by decide) β)
  have hsym : Symmetric K := strip_symm μ (Rect.boltz g l (d*D).val β) 1 (fun _ _ _ => by simp)
  have he := kernel_info μ hsym (Seam.axis_strict C.haar β (d*D) l)
    ((Rect.positive C.haar β l).trans_eq h₂.symm)
    ((Rect.positive C.haar β m).trans_eq h₄.symm)
  rw [h₂,h₄] at he
  rw [box_eq C N p hp (by omega : 1 ≤ 2*k) (by omega),
      box_eq C N p hp (by omega : 1 ≤ 2*(2*k)) (by omega)]
  exact he

end Count
