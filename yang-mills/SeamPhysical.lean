import SeamLayers
import SeamDelete
import SeamTilt
import SeamBound

/-! Interpolate directly in the Wilson action on the original links.
At a suitable weakening of two opposed strips, their covariance equals
the exact interaction between the two cuts. -/
noncomputable section
namespace Seam
open YangMills (GaugeGroup timeAxis)
open MeasureTheory Thermal
open scoped WilsonCut

variable {g : GaugeGroup} {l : Rect.Size} {H : ℕ} [NeZero H]

def base (β : ℝ) (U : Rect.Configuration g l) :=
  Real.exp (-β * Rect.wilsonEnergy U)

def bill (β : ℝ) (i : Fin H) (U : Rect.Configuration g l) :=
  β * layer 1 i U

theorem base_cont (g : GaugeGroup) (l : Rect.Size) (β : ℝ) :
    Continuous (base (g:=g) (l:=l) β) :=
  (continuous_const.mul (Rect.continuous_energy g l)).rexp

omit [NeZero H] in
theorem bill_cont (g : GaugeGroup) (l : Rect.Size) (β : ℝ) (i : Fin H) :
    Continuous (bill (g:=g) (l:=l) β i) :=
  continuous_const.mul (layer_continuous g l 1 i)

def weaken (β : ℝ) (i j : Fin H) (s t : ℝ) (k : Fin H) :=
  β - (if k = i then s*β else 0) - (if k = j then t*β else 0)

variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (β : ℝ)

theorem partial_coupling (hl : (l timeAxis).val = 2*H*1) (hH : 2 ≤ H)
    (i j : Fin H) (s t : ℝ) :
    tilt (Rect.prior g l μ) (base β) (bill β i) (bill β j) s t =
      loop (Rect.prior g l μ) id (List.ofFn fun k : Fin H =>
        Rect.axisKernel μ (weaken β i j s t k) 1 l) := by
  refine Eq.trans ?_ (varying_partition μ 1 (by decide) hl hH (weaken β i j s t)).symm
  apply integral_congr_ae
  filter_upwards with U
  rw [base,← Real.exp_add,bill,bill,← layer_sum 1 (by decide) hl hH]
  apply congrArg Real.exp
  simp only [weaken,neg_sub,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
    ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

def connected (l : Rect.Size) (h : ℕ) [NeZero h] (s t : ℝ) :=
  mixed (Rect.prior g l μ) (base β) (bill β (firstCut h)) (bill β (secondCut h)) s t

theorem log_corners {h : ℕ} [NeZero h] (hl : (l timeAxis).val = 2*(2*h)*1) :
    let Z := tilt (Rect.prior g l μ) (base β) (bill β (firstCut h)) (bill β (secondCut h))
    interaction (Rect.prior g l μ) (Rect.axisKernel μ β 1 l) h =
      Real.log (Z 1 1) - Real.log (Z 1 0) - Real.log (Z 0 1) + Real.log (Z 0 0) := by
  have hh := NeZero.ne h
  have hd : firstCut h ≠ secondCut h := by
    simp only [firstCut, secondCut, ne_eq, Fin.ext_iff]
    omega
  have same := partial_coupling μ β hl (by omega : 2 ≤ 2*h) (firstCut h) (secondCut h)
  have e₀ : weaken β (firstCut h) (secondCut h) 0 0 = off β ∅ := by
    funext k
    simp [weaken,off]
  have e₁ : weaken β (firstCut h) (secondCut h) 1 0 = off β {firstCut h} := by
    funext k
    by_cases hk : k = firstCut h <;> simp [weaken,off,hk]
  have e₂ : weaken β (firstCut h) (secondCut h) 0 1 = off β {secondCut h} := by
    funext k
    by_cases hk : k = secondCut h <;> simp [weaken,off,hk]
  have e₃ : weaken β (firstCut h) (secondCut h) 1 1 = off β {firstCut h,secondCut h} := by
    funext k
    by_cases hx : k = firstCut h
    · subst k
      simp [weaken,off,hd]
    by_cases hy : k = secondCut h
    · subst k
      simp [weaken,off,hd.symm]
    simp [weaken,off,hx,hy]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := four_values μ β 1 l h
  simp only [same,e₀,e₁,e₂,e₃,off_loop,h₀,h₁,h₂,h₃]
  unfold interaction
  ring

theorem physical {h : ℕ} [NeZero h] (hl : (l timeAxis).val = 2*(2*h)*1) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ t ∈ Set.Ioo (0:ℝ) 1,
      interaction (Rect.prior g l μ) (Rect.axisKernel μ β 1 l) h = connected μ β l h s t := by
  rw [log_corners μ β hl]
  exact rectangle (Rect.prior g l μ) (base_cont g l β) (fun _ => Real.exp_pos _)
    (bill_cont g l β (firstCut h)) (bill_cont g l β (secondCut h))

end Seam
