import YangMills.PerturbativeMatching.NativeLattice
import CountPressure

/-! Native stress representatives at finite lattice spacing.

The reflection calculation is adapted from
YangMills/WilsonProof/NativeSupport/IssuedRuns/FinalWilsonData.lean
in yang-mills-group/OpenAI-YM-20261104, commit
c1bb5a5566b2bad9d593980d470439f815895317 (Apache-2.0).
Here we specialize to fixed grade-four representatives and separately
identify the unsigned exchange with Count's change of lattice axes. -/
set_option autoImplicit false
noncomputable section
namespace NativeStress
open YangMills YangMills.Wilson YangMills.PerturbativeMatching Filter

variable {g : GaugeGroup}

private theorem reflectedSite {l : ℕ+} (x : Site l) :
    YM.Lattice.affine (YM.Signed.mirror timeAxis) 0 x = timeMirror x := by
  funext i
  by_cases h : i = timeAxis
  · subst i
    simp [YM.Lattice.affine, YM.Signed.act, YM.Signed.mirror, timeMirror]
  · simp [YM.Lattice.affine, YM.Signed.act, YM.Signed.mirror, timeMirror, h, Ne.symm h]

private theorem reflectedLinks {l : ℕ+} (U : Configuration g l) :
    YM.Lattice.pull (YM.Signed.mirror timeAxis) 0 U = timeMirrorLinks U := by
  funext e
  rcases e with ⟨x,i⟩
  change (YM.Lattice.Step.rotate (YM.Lattice.posDir i) (YM.Signed.mirror timeAxis)).read U
      (YM.Lattice.affine (YM.Signed.mirror timeAxis) 0 x) = _
  rw [reflectedSite]
  by_cases h : i = timeAxis
  · subst i
    rfl
  · simp [YM.Lattice.posDir, YM.Lattice.Step.rotate, YM.Signed.mirror, YM.Lattice.Step.read,
      YM.Lattice.Step.used, timeMirrorLinks, h, Ne.symm h]

private def axisExchange : YM.Signed := ⟨Equiv.swap (0:YM.Axis) YM.timeAxis, fun _ => false⟩

private theorem exchangedSite {l : ℕ+} (x : Site l) :
    YM.Lattice.affine axisExchange 0 x = Count.swapSite x := by
  rw [YM.Lattice.affine, add_zero]
  rfl

private theorem exchangedLinks {l : ℕ+} (U : Configuration g l) :
    YM.Lattice.pull axisExchange 0 U = Count.swapLinks U := by
  funext e
  change (YM.Lattice.Step.rotate (YM.Lattice.posDir e.2) axisExchange).read U
    (YM.Lattice.affine axisExchange 0 e.1) = _
  rw [exchangedSite]
  rfl

variable (A : YM.Family g.core) (h : A.Makes) (a : A.book.Ref 4)
include h

theorem reflected (ha : A.book.adj 4 YM.timeAxis a = a) :
    WilsonPair.Reflected (wilsonFamily A) ⟨4,a⟩ := by
  filter_upwards [eventually_ge_atTop (A.ref 4)] with N hn
  intro p x U
  change Site (A.side N p) at x
  change Configuration g (A.side N p) at U
  change A.O N p (d := 4) a (timeMirror x) U =
    star (A.O N p (d := 4) a x (timeMirrorLinks U))
  calc
    _ = A.O N p (d := 4) (A.book.adj 4 YM.timeAxis a) (timeMirror x) U := by rw [ha]
    _ = _ := by
      rw [← reflectedSite, ← reflectedLinks]
      exact (A.rotated h hn (star a) (YM.Signed.mirror timeAxis) x 0 U).trans
        (A.reality h hn a x _)

private theorem rotatedAt {d : ℕ} (a : A.book.Ref d) :
    Count.Symmetry (wilsonFamily A) ⟨d,a⟩
      ⟨d,A.book.mirrorGroup d (⟨Equiv.swap (0:YM.Axis) YM.timeAxis,fun _ => false⟩ : YM.Signed) a⟩ := by
  filter_upwards [eventually_ge_atTop (A.ref d)] with N hn
  intro p x U
  change Site (A.side N p) at x
  change Configuration g (A.side N p) at U
  change A.O N p (d := d) a x (Count.swapLinks U) =
    A.O N p (d := d) (A.book.mirrorGroup d axisExchange a) (Count.swapSite x) U
  rw [← exchangedSite, ← exchangedLinks]
  exact (A.rotated h hn a axisExchange x 0 U).symm


theorem rotated :
    Count.Symmetry (wilsonFamily A) ⟨4,a⟩
      ⟨4,A.book.mirrorGroup 4 (⟨Equiv.swap (0:YM.Axis) YM.timeAxis,fun _ => false⟩ : YM.Signed) a⟩ :=
  rotatedAt A h a

theorem closed : ∀ v : (wilsonFamily A).Token, ∃ w, Count.Symmetry (wilsonFamily A) v w := by
  change ∀ v : A.book.Token, ∃ w, Count.Symmetry (wilsonFamily A) v w
  rintro ⟨d,u⟩
  exact ⟨_, rotatedAt A h u⟩

end NativeStress
