import FrostGeometry
import FrostBase

/-! A spatial Wilson loop around a rectangle of size k by one.
The boundary product is the product of a first face and the transported
boundary of the remaining ribbon. -/
noncomputable section
namespace Frost
open YangMills (GaugeGroup Directions Axis)
open Finset
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

def along (x : Rect.Site l) (j : ℕ) : Rect.Site l :=
  x + Pi.single (1 : Axis) (j : ZMod (l 1).val)

theorem along_zero (x : Rect.Site l) : along x 0 = x := by simp [along]

theorem along_succ (x : Rect.Site l) (j : ℕ) :
    along x (j+1) = along (x + Pi.single (1:Axis) 1) j := by
  funext a
  by_cases ha : a = 1
  · subst a
    simp [along,add_assoc,add_comm (1 : ZMod (l 1).val)]
  simp [along,ha]

def plane : Directions := ⟨(0,1),by decide⟩

def strip (k : ℕ) (x : Rect.Site l) : Finset (Seam.Face l) :=
  (range k).image (fun j => (along x j,plane))

private theorem face_inj (k : ℕ) (x : Rect.Site l) (hk : k ≤ (l 1).val) :
    Set.InjOn (fun j => (along x j,plane)) (↑(range k) : Set ℕ) := by
  intro i hi j hj he
  have hi' := (mem_range.mp hi).trans_le hk
  have hj' := (mem_range.mp hj).trans_le hk
  have hx : along x i = along x j := (Prod.mk.inj he).1
  have hh := congrFun hx 1
  simp only [along,Pi.add_apply,Pi.single_eq_same,add_right_inj] at hh
  exact (ZMod.val_natCast_of_lt hi').symm.trans
    ((congrArg ZMod.val hh).trans (ZMod.val_natCast_of_lt hj'))

theorem strip_card (k : ℕ) (x : Rect.Site l) (hk : k ≤ (l 1).val) :
    (strip k x).card = k := by
  rw [strip,card_image_of_injOn (face_inj k x hk),card_range]

/-- Product of the next k links along the second axis. -/
def march : ℕ → Rect.Site l → Rect.Configuration g l → g.image :=
  Nat.rec (motive:=fun _ => Rect.Site l → Rect.Configuration g l → g.image)
    (fun _ _ => 1) fun _ prev x U => U (x,1) * prev (x + Pi.single (1:Axis) 1) U

private theorem march_succ (k : ℕ) (x : Rect.Site l) (U : Rect.Configuration g l) :
    march (k+1) x U = U (x,1) * march k (x + Pi.single (1:Axis) 1) U := rfl

def ribbon (k : ℕ) (x : Rect.Site l) (U : Rect.Configuration g l) :=
  U (x,0) * march k (x + Pi.single (0:Axis) 1) U * (U (along x k,0))⁻¹ * (march k x U)⁻¹

theorem ribbon_zero (x : Rect.Site l) (U : Rect.Configuration g l) : ribbon 0 x U = 1 := by
  simp [ribbon,march,along_zero]

theorem ribbon_succ (k : ℕ) (x : Rect.Site l) (U : Rect.Configuration g l) :
    ribbon (k+1) x U =
      Rect.plaquette U x 0 1 *
      (U (x,1) * ribbon k (x + Pi.single (1:Axis) 1) U * (U (x,1))⁻¹) := by
  unfold ribbon Rect.plaquette
  rw [march_succ,march_succ,along_succ,add_right_comm x (Pi.single (0:Axis) 1) (Pi.single (1:Axis) 1)]
  group

theorem ribbon_cont (g : GaugeGroup) (k : ℕ) (x : Rect.Site l) :
    Continuous (ribbon (g:=g) k x) := by
  induction k generalizing x with
  | zero => simp only [show ribbon (g:=g) 0 x = fun _ => 1 from funext (ribbon_zero x)]
            exact continuous_const
  | succ k ih =>
    have hp : Continuous (fun U : Rect.Configuration g l => Rect.plaquette U x 0 1) := by
      unfold Rect.plaquette
      fun_prop
    exact (show ribbon (g:=g) (k+1) x = _ from funext (ribbon_succ k x)) ▸
      hp.mul (((continuous_apply (x,1)).mul (ih _)).mul (continuous_apply (x,1)).inv)

theorem ribbon_act (k : ℕ) (x : Rect.Site l) (σ : Rect.Site l → g.image)
    (U : Rect.Configuration g l) :
    ribbon k x (Orbit.act σ U) = σ x * ribbon k x U * (σ x)⁻¹ := by
  induction k generalizing x with
  | zero => simp [ribbon_zero]
  | succ k ih =>
    rw [ribbon_succ,ribbon_succ,Orbit.plaquette,ih]
    simp only [Orbit.act,Orbit.tip]
    group

theorem ribbon_gauge (k : ℕ) (x : Rect.Site l) (σ : Rect.Site l → g.image)
    (U : Rect.Configuration g l) :
    Mirror.w (ribbon k x (Orbit.act σ U)) = Mirror.w (ribbon k x U) := by
  rw [ribbon_act,Mirror.w_swap,inv_mul_cancel_left]

theorem ribbon_cost_cont (g : GaugeGroup) (k : ℕ) (x : Rect.Site l) :
    Continuous (fun U : Rect.Configuration g l => Mirror.w (ribbon k x U)) := by
  have he := (ribbon_cont g k x).subtype_val.subtype_val.matrix_trace
  exact continuous_const.sub ((Complex.continuous_re.comp he).div_const _)

theorem ribbon_local (k : ℕ) (x : Rect.Site l) {d : ℕ}
    (hx : (x YangMills.timeAxis).val = d) (U V : Rect.Configuration g l)
    (h : ∀ e, Rect.atSlice d e → U e = V e) : ribbon k x U = ribbon k x V := by
  induction k generalizing x with
  | zero => simp [ribbon_zero]
  | succ k ih =>
    have ha : YangMills.timeAxis ≠ 0 := by decide
    have hb : YangMills.timeAxis ≠ 1 := by decide
    have ht : ((x + Pi.single (1:Axis) 1 : Rect.Site l) YangMills.timeAxis).val = d :=
      by simp [hb,hx]
    rw [ribbon_succ,ribbon_succ,ih _ ht,Rect.plaquette,Rect.plaquette,
      h (x,0) ⟨hx,ha.symm⟩,h (x,1) ⟨hx,hb.symm⟩,
      h (x + Pi.single (1:Axis) 1,0) ⟨ht,ha.symm⟩,
      h (x + Pi.single (0:Axis) 1,1) ⟨by simp [ha,hx],hb.symm⟩]

theorem sqrt_mul (u v : g.image) :
    Real.sqrt (Mirror.w (u*v)) ≤ Real.sqrt (Mirror.w u) + Real.sqrt (Mirror.w v) := by
  obtain ⟨f,_,_,hf⟩ := embedding (by norm_num : (0:ℝ) ≤ 4) g
  have he (a b : g.image) : ‖f b - f a‖ = Real.sqrt (Mirror.w (a⁻¹*b)) := by
    have hh := hf a b
    norm_num at hh
    rw [← hh,Real.sqrt_sq (norm_nonneg _)]
  have ht := norm_sub_le_norm_sub_add_norm_sub (f (u*v)) (f u) (f 1)
  rw [he,he,he,inv_mul_cancel_left,inv_one,one_mul,one_mul,add_comm (Real.sqrt (Mirror.w v))] at ht
  exact ht

private theorem sum_bound (k : ℕ) (x : Rect.Site l) (U : Rect.Configuration g l) :
    Real.sqrt (Mirror.w (ribbon k x U)) ≤
      ∑ j ∈ range k, Real.sqrt (Seam.observable (along x j,plane) U) := by
  induction k generalizing x with
  | zero =>
    have hz : Mirror.w (1:g.image) = 0 := by
      have hn : (0:ℝ) < ((g.n+1:ℕ):ℝ) := by positivity
      change 1 - (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re / ((g.n+1:ℕ):ℝ) = 0
      rw [Matrix.trace_one,Fintype.card_fin,Complex.natCast_re,div_self hn.ne',sub_self]
    simp [ribbon_zero,hz]
  | succ k ih =>
    rw [ribbon_succ,sum_range_succ',along_zero,add_comm (∑ _ ∈ _, _)]
    apply (sqrt_mul _ _).trans
    rw [Mirror.w_swap (_ * _) (_ : g.image)⁻¹,inv_mul_cancel_left]
    simp_rw [along_succ]
    exact add_le_add le_rfl (ih _)

theorem ribbon_le (k : ℕ) (x : Rect.Site l) (U : Rect.Configuration g l)
    (hk : k ≤ (l 1).val) :
    Mirror.w (ribbon k x U) ≤ (k:ℝ) * ∑ p ∈ strip k x, Seam.observable p U := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sum_bound k x U) 2
  rw [Real.sq_sqrt (Mirror.w_nonneg _)] at hs
  refine hs.trans ((sq_sum_le_card_mul_sum_sq (s:=range k)
    (f:=fun j => Real.sqrt (Seam.observable (along x j,plane) U))).trans_eq ?_)
  rw [card_range,strip,Finset.sum_image (face_inj k x hk)]
  exact congrArg (fun y : ℝ => (k:ℝ)*y) (Finset.sum_congr rfl
    fun j _ => Real.sq_sqrt (Mirror.face_nonneg _ _))

end Frost
