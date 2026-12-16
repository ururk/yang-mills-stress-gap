import YM.Spec.Closed
import NativeSigned
import NativeInsert

/-! Choose two raw representatives on one native refinement.
The final lemma only needs compatibility at the time-time stress label. -/
noncomputable section
namespace NativeStress
open YangMills YangMills.PerturbativeMatching

variable {g : GaugeGroup} {A : YM.Family g.core} {f : YM.Extraction.Order}
    {S : YM.Table A.book}

theorem from_final (F : YM.Spec.Final A f S) :
    ∃ a b : A.book.Ref 4,
      S.project 4 a = F.sector.energy YM.timeAxis YM.timeAxis ∧
      S.project 4 b = F.sector.energy 0 0 ∧
      WilsonPair.Reflected (wilsonFamily A) ⟨4, a⟩ ∧
      WilsonPair.Reflected (wilsonFamily A) ⟨4, b⟩ ∧
      Count.Symmetry (wilsonFamily A) ⟨4, a⟩ ⟨4, b⟩ := by
  have h := F.phase.transport
  obtain ⟨a, ha, ra, rb, hb⟩ := representatives F.room.kernel.spin F.sector.energy
    (h.conserved.real YM.timeAxis YM.timeAxis) (raw_of_transport h.spots h.spin)
  exact ⟨a, A.book.mirrorGroup 4 swap a, ha, hb, reflected A F.room.cutoff a ra,
    reflected A F.room.cutoff _ rb, rotated A F.room.cutoff a⟩

theorem paired_of_final (F : YM.Spec.Final A f S) (T : Hierarchy (wilsonFamily A))
    (hp : ∀ a : A.book.Ref 4, S.project 4 a = F.sector.energy YM.timeAxis YM.timeAxis →
      T.project ⟨4, a⟩ = WilsonPair.density T) :
    Count.Paired (wilsonFamily A) T := by
  obtain ⟨a, b, ha, _, ra, rb, hs⟩ := from_final F
  exact ⟨⟨4, a⟩, ⟨4, b⟩, hp a ha, ra, rb, hs⟩

end NativeStress
