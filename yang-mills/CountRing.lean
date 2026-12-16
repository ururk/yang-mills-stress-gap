import CountSampleBase
import CountContrast
import CountVariation
import CutTranslate

/-! A circle of spatial offsets at spacing two. Translation of the
Wilson pair turns two spatial differences into one periodic Laplacian. -/
noncomputable section
namespace Count
open Thermal WilsonCut YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

theorem spatialMoment_sub (L : WilsonData B C) (v : C.Token) (N p : ℕ)
    (b c : Site (C.period p * C.denominator N)) (j : ℕ) :
    spatialMoment C v N p b c j = spatialMoment C v N p 0 (c-b) j := by
  let _ := C.probability
  let y (i : Fin 2) := if i = 0 then 0 else (c-b) + tick C N p (2*j)
  let f (U : Configuration g (C.period p * C.denominator N)) :=
    ∏ i : Fin 2, C.insertion N p v (y i) U
  have hf : Continuous f := continuous_finsetProd _ fun _ _ => L.regular.continuous _ _ _ _
  apply congrArg Complex.re
  refine Eq.trans ?_ (integral_translate C.haar (C.beta N p) b f hf).symm
  apply integral_congr_ae
  filter_upwards with U
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← L.translate N p v (y i) b U]
  have he : y i + b = (if i = 0 then b else c + tick C N p (2*j)) := by
    unfold y
    split <;> abel
  rw [he]

section
variable (C : WilsonFamily g) (N p H : ℕ) (hH : (C.period p).val = 2*H)

private def walk : ℤ →+ Site (C.period p * C.denominator N) where
  toFun n := n • hop C N p
  map_zero' := zero_smul _ _
  map_add' := fun x y => add_smul x y _

include hH in
private theorem return_zero : walk C N p H = 0 := by
  change (H:ℤ) • hop C N p = 0
  rw [natCast_zsmul]
  funext a
  rw [Pi.smul_apply, Pi.zero_apply]
  by_cases ha : a = 0
  · subst a
    rw [hop, Pi.single_eq_same, nsmul_eq_mul, ← Nat.cast_mul,
      show H*(2*(C.denominator N).val) = (C.period p * C.denominator N).val by
        rw [PNat.mul_coe,hH]; ring, ZMod.natCast_self]
  · rw [hop, Pi.single_eq_of_ne ha, smul_zero]

def atSite : ZMod H →+ Site (C.period p * C.denominator N) :=
  ZMod.lift H ⟨walk C N p, return_zero C N p H hH⟩

theorem atSite_cast (k : ℤ) :
    atSite C N p H hH (k : ZMod H) = k • hop C N p := by
  rw [atSite,ZMod.lift_coe]
  rfl

theorem atSite_one : atSite C N p H hH 1 = hop C N p := by
  simpa using atSite_cast C N p H hH 1

theorem atSite_time (x : ZMod H) : atSite C N p H hH x timeAxis = 0 := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
  rw [atSite_cast, Pi.smul_apply, hop_time, smul_zero]

theorem atSite_nat (k : ℕ) :
    atSite C N p H hH (k : ZMod H) =
      Pi.single (0:Axis) (↑((2*k)*(C.denominator N).val : ℕ)) := by
  rw [← Int.cast_natCast, atSite_cast, natCast_zsmul, hop]
  funext a
  by_cases ha : a = 0
  · subst a
    rw [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same, nsmul_eq_mul, ← Nat.cast_mul,
      show k * (2 * (C.denominator N).val) = 2*k*(C.denominator N).val by ring]
  · rw [Pi.smul_apply, Pi.single_eq_of_ne ha, smul_zero, Pi.single_eq_of_ne ha]

theorem atSite_injective [NeZero H] : Function.Injective (atSite C N p H hH) := by
  have hpos := (C.denominator N).property
  have he (x : ZMod H) :
      (atSite C N p H hH x 0).val = (2*x.val)*(C.denominator N).val := by
    have hx := atSite_nat C N p H hH x.val
    rw [ZMod.natCast_zmod_val] at hx
    rw [hx, Pi.single_eq_same, ZMod.val_natCast_of_lt]
    rw [PNat.mul_coe,hH]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left x.val_lt (by decide)) hpos
  intro x y h
  have hz := he x
  rw [h,he] at hz
  have hxy := Nat.eq_of_mul_eq_mul_right hpos hz
  exact ZMod.val_injective H (by omega)

end

section
variable (C : WilsonFamily g) (v : C.Token) (N p H : ℕ) (hH : (C.period p).val = 2*H)

def alongPair (x : ZMod H) (j : ℕ) :=
  spatialMoment C v N p 0 (atSite C N p H hH x) j

def alongDiff (x y : ZMod H) (j : ℕ) :=
  pairDiff C v N p (0+atSite C N p H hH x) (hop C N p+atSite C N p H hH x)
    (0+atSite C N p H hH y) (hop C N p+atSite C N p H hH y) j

end

theorem along_lap (L : WilsonData B C) (v : C.Token) (N p H : ℕ)
    (hH : (C.period p).val = 2*H) (x y : ZMod H) (j : ℕ) :
    alongDiff C v N p H hH x y j = lap (fun k => alongPair C v N p H hH k j) (y-x) := by
  let u := atSite C N p H hH
  let h := hop C N p
  unfold alongDiff pairDiff
  simp only [zero_add]
  rw [spatialMoment_sub L v N p (u x) (u y),
    spatialMoment_sub L v N p (u x) (h+u y),
    spatialMoment_sub L v N p (h+u x) (u y),
    spatialMoment_sub L v N p (h+u x) (h+u y)]
  rw [show h + u y - u x = u y - u x + h by abel,
    show u y - (h + u x) = u y - u x - h by abel,
    show h + u y - (h + u x) = u y - u x by abel]
  simp only [lap,alongPair,map_add,map_sub,atSite_one,u,h]

theorem signal_lap (L : WilsonData B C) (v : C.Token) (N p H : ℕ)
    (hH : (C.period p).val = 2*H) (x y : ZMod H) :
    signal (alongDiff C v N p H hH) x y =
      lap (fun k => curvature (alongPair C v N p H hH k) 1) (y-x) := by
  simp only [signal,curvature,along_lap L,lap]
  ring

theorem eventual_lap (L : WilsonData B C) (v : C.Token) :
    ∀ᶠ N in atTop, ∀ (p H : ℕ) (hH : (C.period p).val = 2*H) [NeZero H],
      ∀ x y : ZMod H, signal (alongDiff C v N p H hH) x y =
        lap (fun k => curvature (alongPair C v N p H hH k) 1) (y-x) :=
  Eventually.of_forall fun N p H hH _ => signal_lap L v N p H hH

end Count
