import ThermalFour

/-!
Products over all strips with the unmarked factors equal to one give the
same observables as the ordered two-point and four-point insertions.
-/
namespace WilsonStrip
open YangMills YangMills.Wilson WilsonCut

variable {g : GaugeGroup} {C : WilsonFamily g}

theorem two_marks (v : C.Token) (N p H j : ℕ) (hj : 1 ≤ j) (h : j < H)
    (U : Configuration g (C.period p * C.denominator N)) :
    (∏ i : Fin H, if i.val = 0 ∨ i.val = j then
      C.insertion N p v (tick C N p (2*i.val)) U else 1) =
      ∏ i : Fin 2, C.insertion N p v (if i = 0 then 0 else tick C N p (2*j)) U := by
  let z : Fin H := ⟨0,by omega⟩
  let b : Fin H := ⟨j,h⟩
  have hzb : z ≠ b := by
    intro he
    have : 0 = j := congrArg Fin.val he
    omega
  have he : (Finset.univ.filter fun i : Fin H => i.val = 0 ∨ i.val = j) = {z,b} := by
    ext i
    simp [Fin.ext_iff, z, b]
  rw [← Finset.prod_filter, he, Finset.prod_pair hzb, Fin.prod_univ_two]
  have ht : tick C N p 0 = 0 := by
    rw [tick, Nat.zero_mul, Nat.cast_zero, Pi.single_zero]
  simp [z, b, ht]

theorem four_marks (v : C.Token) (N p H : ℕ) (h : 4 ≤ H)
    (U : Configuration g (C.period p * C.denominator N)) :
    (∏ i : Fin H, if i.val < 4 then C.insertion N p v (tick C N p (2*i.val)) U else 1) =
      ∏ i : Fin 4, C.insertion N p v (tick C N p (2*i.val)) U := by
  rw [← Finset.prod_filter]
  symm
  refine Finset.prod_bij (fun i _ => Fin.castLE h i) ?_ ?_ ?_ (fun i _ => rfl)
  · exact fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
  · exact fun i _ j _ he => Fin.ext (congrArg (fun k : Fin H => k.val) he)
  · intro i hi
    exact ⟨⟨i.val,(Finset.mem_filter.mp hi).2⟩,Finset.mem_univ _,rfl⟩

end WilsonStrip
