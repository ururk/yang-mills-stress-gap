import CountSwapBase
import CountRing

/-! The axis exchange maps each spatial ring measurement to an
ordinary temporal two-point measurement with a displaced second mark. -/
noncomputable section
namespace Count
open WilsonCut YangMills YangMills.Wilson Filter

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

theorem swapped (L : WilsonData B C) {v w : C.Token} (hs : Symmetry C v w) :
    ∀ᶠ N in atTop, ∀ p H (hH : (C.period p).val = 2*H) (n j : ℕ),
      spatialMoment C v N p 0 (atSite C N p H hH (n:ZMod H)) j =
      spatialMoment C w N p 0 (atSite C N p H hH (j:ZMod H)) n := by
  filter_upwards [swapped_pair L hs] with N hn p H hH n j
  apply congrArg Complex.re
  refine (hn p (atSite C N p H hH (n:ZMod H) + tick C N p (2*j))).trans ?_
  rw [swap_add,atSite_nat,atSite_nat,tick,tick,swap_single,swap_single,
    show swapAxis 0 = timeAxis from Equiv.swap_apply_left _ _,
    show swapAxis timeAxis = 0 from Equiv.swap_apply_right _ _,add_comm]

theorem swapped_along (L : WilsonData B C) {v w : C.Token} (hs : Symmetry C v w) :
    ∀ᶠ N in atTop, ∀ p H (hH : (C.period p).val = 2*H) (n j : ℕ),
      alongPair C v N p H hH (n:ZMod H) j = alongPair C w N p H hH (j:ZMod H) n :=
  swapped L hs

end Count
