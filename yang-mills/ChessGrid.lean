import BondPaths

/-! Square cells indexed by their lower left vertices. -/
namespace Chess

abbrev Grid (n : ℕ) := Fin n × Fin n

def mixedCell {n : ℕ} (v : Grid (n+1) → Bool) (p : Grid n) :=
  ¬ (v (p.1.castSucc,p.2.castSucc) = v (p.1.succ,p.2.castSucc) ∧
     v (p.1.castSucc,p.2.castSucc) = v (p.1.castSucc,p.2.succ) ∧
     v (p.1.castSucc,p.2.castSucc) = v (p.1.succ,p.2.succ))

end Chess
