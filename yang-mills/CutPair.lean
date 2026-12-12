import CutTranslate
import CutWindow

/-! Periodic reflection symmetry of an identical-token Wilson pair and
of its second difference with step two in physical time. -/
noncomputable section
namespace WilsonCut
open YangMills YangMills.Wilson MeasureTheory

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

def corr (C : WilsonFamily g) (v : C.Token) (N p n : ℕ) : ℝ :=
  (C.finiteMoment N p (fun _ : Fin 2 => v)
    (fun i => if i = 0 then 0 else tick C N p n)).re

lemma tick_period (C : WilsonFamily g) (N p : ℕ) :
    tick C N p (C.period p).val = 0 := by
  have hz : ((↑((C.period p).val * (C.denominator N).val)) :
      ZMod (C.period p * C.denominator N).val) = 0 := ZMod.natCast_self _
  unfold tick
  rw [hz]
  exact Pi.single_zero _

lemma mirror_tick_sub (C : WilsonFamily g) (N p : ℕ) {H : ℕ}
    (h : (C.period p).val = 2*H) (n : ℕ) (hn : n ≤ 2*H) :
    timeMirror (tick C N p (2*H-n)) = tick C N p n := by
  apply add_right_cancel (b := tick C N p (2*H-n))
  rw [mirror_tick_add, tick_add, Nat.sub_add_cancel hn, ← h, tick_period]

theorem corr_symm (L : WilsonData B C) {v : C.Token} {N : ℕ}
    (hv : ∀ p x U, C.insertion N p v (timeMirror x) U =
      star (C.insertion N p v x (timeMirrorLinks U))) (p : ℕ) {H : ℕ}
    (h : (C.period p).val = 2*H) (n : ℕ) (hn : n ≤ 2*H) :
    corr C v N p n = corr C v N p (2*H-n) := by
  have hpair := pair_cross L hv p (2*H-n) 0
  rw [Nat.add_zero (2*H-n)] at hpair
  unfold corr
  rw [← hpair]
  apply congrArg Complex.re
  unfold WilsonFamily.finiteMoment
  apply integral_congr_ae
  filter_upwards with U
  have hz : tick C N p 0 = 0 := add_right_cancel (b := tick C N p 0)
    ((tick_add C N p 0 0).trans (zero_add _).symm)
  rw [← hv, mirror_tick_sub C N p h n hn, hz]
  simp [Fin.prod_univ_two]
  exact mul_comm _ _

theorem delta_symm (L : WilsonData B C) {v : C.Token} {N : ℕ}
    (hv : ∀ p x U, C.insertion N p v (timeMirror x) U =
      star (C.insertion N p v x (timeMirrorLinks U))) (p : ℕ) {H : ℕ}
    (h : (C.period p).val = 2*H) (a : ℕ) (ha : 1 ≤ a) (haH : a < H-2) :
    delta (corr C v N p) (2*a) = delta (corr C v N p) (2*((H-2)-a)) := by
  have hs := corr_symm L hv p h
  unfold delta
  rw [hs (2*a) (by omega), hs (2*a+2) (by omega), hs (2*a+4) (by omega),
    show 2*H - 2*a = 2*((H-2)-a) + 4 by omega,
    show 2*H - (2*a+2) = 2*((H-2)-a) + 2 by omega,
    show 2*H - (2*a+4) = 2*((H-2)-a) by omega]
  ring

end WilsonCut
