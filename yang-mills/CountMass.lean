import CountTrack
import CountTelescope
import CountSwap
import CountRingBound

/-! The squared Gram mass is bounded by H times the square of a fixed
combination of separated moments. No short-distance norms enter. -/
noncomputable section
namespace Count
open Thermal WilsonStrip WilsonCut WilsonPair YangMills YangMills.Wilson Filter
open scoped WilsonCut Topology

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

theorem gram_linear (L : WilsonData B C) {v w : C.Token}
    (hv : Reflected C v) (hw : Reflected C w) (hs : Symmetry C v w) :
    ∀ᶠ N in atTop, ∀ (p H : ℕ) [NeZero H] (hH : (C.period p).val = 2*H), 6 ≤ H →
      mass (signal (alongDiff C v N p H hH)) ≤ (H:ℝ) *
        (3*curvature (track C v N p) 1 + 8*(corr C w N p 2 - corr C w N p 4))^2 := by
  filter_upwards [axis_majorant L hw,axis_endpoints L hw,swapped_along L hs,lap_bound L hv]
    with N ha he hsw hd p H _ hH hh
  obtain ⟨h₁,h₂⟩ := he p H hH hh
  have h (j n : ℕ) (hn : 1 ≤ n) (hl : n+3 ≤ H) :
      |curvature (fun i => alongPair C w N p H hH (j:ZMod H) i) n| ≤
        curvature (fun i => corr C w N p (2*i)) n :=
    ha p H hH hh _ (atSite_time C N p H hH _) n hn hl
  exact linear hh (alongPair C v N p H hH) (fun j n => alongPair C w N p H hH j n)
    (fun i => corr C w N p (2*i)) _ (hsw p H hH) h h₁ h₂ (signal_lap L v N p H hH)
    (hd p H hH hh)

theorem observed_success (L : WilsonData B C) {v : C.Token} (hv : Reflected C v) :
    ∀ᶠ N in atTop, ∀ (p H : ℕ) [NeZero H] (hH : (C.period p).val = 2*H), 6 ≤ H →
      ∀ (q ε α b c : ℝ), 0 < q → q ≤ 1 → 0 < ε →
      (∀ (J : Type) [Fintype J] [Nonempty J] (z : ℕ → ℝ) (P : J → J → ℕ → ℝ),
        0 < z H → Polynomial H α b c z P → ∃ t : ℕ, Checks H t q ε ((H:ℝ)^α) z P) →
      Observed H α b c (Z C N p) (alongDiff C v N p H hH) →
      Success C v q (fun _ => ε) N p := by
  let _ := C.probability
  filter_upwards [translated_represents L hv,mixed_contrast L v]
    with N hr hm p H _ hH hh q ε α b c hq hq' he hs ht
  let u := atSite C N p H hH
  let M := fun x => contrast C L.regular v N p (0 + u x) (hop C N p + u x)
  let K := WilsonStrip.empty C N p
  let μ := law C N p
  have hu (x) : u x timeAxis = 0 := atSite_time C N p H hH x
  have ho (x) : (0 + u x) timeAxis = 0 := by rw [zero_add,hu]
  have ht' (x) : (hop C N p + u x) timeAxis = 0 := by rw [Pi.add_apply,hu,hop_time,add_zero]
  have hr' (x) : Represents μ K (M x) H (track C v N p)
      (fourthDiff C v N p 0 (hop C N p)) :=
    hr p H hH (by omega) _ _ _ rfl (hop_time _ _ _) (hu x)
  have hm' (x y : ZMod H) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) :
      mixed μ K M H x y j = Z C N p H * alongDiff C v N p H hH x y j :=
    hm p H hH (by omega) _ _ _ _ (ho x) (ht' x) (ho y) (ht' y) j hj (by omega)
  obtain ⟨t,htK⟩ := hs _ _ _ (positive_partition C N p H (by omega)) (of_observed ht hm')
  unfold Success
  rw [hH,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact fun _ hn h => Count.normalized μ hr' hn h hq hq' he htK

end Count
