import November

/-! Transport of the normalized colour coordinates under a quotient with the
same Lie algebra. Surjectivity is needed for the reverse invariance implication. -/

noncomputable section
namespace Signs
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

variable {g h : GaugeGroup}

/-- An equivariant real linear identification preserving the matrix trace
pairing divided by the representation dimension. -/
structure Frame (π : g.image →* h.image) where
  equiv : h.lieAlgebra ≃ₗ[ℝ] g.lieAlgebra
  traceForm (X Y : h.lieAlgebra) :
    -((equiv X).val * (equiv Y).val).trace.re =
      ((g.n+1 : ℕ) : ℝ) * (-(X.val * Y.val).trace.re / ((h.n+1 : ℕ) : ℝ))
  adjoint (u : g.image) (X Y : h.lieAlgebra)
      (he : Y.val = (π u).val.val * X.val * star (π u).val.val) :
    (equiv Y).val = u.val.val * (equiv X).val * star u.val.val

namespace Frame
variable {π : g.image →* h.image}

theorem rank (A : Frame π) :
    Module.finrank ℝ g.lieAlgebra = Module.finrank ℝ h.lieAlgebra :=
  A.equiv.finrank_eq.symm

private def color (B : Maxwell.Coordinates h) : Maxwell.Color B.m →ₗ[ℝ] h.lieAlgebra :=
  B.matrix.codRestrict h.lieAlgebra (fun x => by rw [← B.colors]; exact ⟨x, rfl⟩)

def coordinates (A : Frame π) (B : Maxwell.Coordinates h) : Maxwell.Coordinates g where
  m := B.m
  matrix := g.lieAlgebra.subtype.comp (A.equiv.toLinearMap.comp (color B))
  colors := by
    ext Z
    constructor
    · rintro ⟨x, rfl⟩
      exact (A.equiv (color B x)).property
    · intro hz
      let Y := A.equiv.symm ⟨Z, hz⟩
      have hy : Y.val ∈ LinearMap.range B.matrix := by rw [B.colors]; exact Y.property
      obtain ⟨x, hx⟩ := hy
      have he : color B x = Y := Subtype.ext hx
      refine ⟨x, ?_⟩
      change (A.equiv (color B x)).val = Z
      rw [he]; unfold Y; rw [A.equiv.apply_symm_apply]
  traceForm := by
    intro x y
    refine (A.traceForm (color B x) (color B y)).trans ?_
    congr 1
    change -(B.matrix x * B.matrix y).trace.re / ((h.n+1 : ℕ) : ℝ) = _
    rw [B.traceForm, mul_div_cancel_left₀ _ (by positivity)]
  shell := B.shell
  shell_iff := B.shell_iff
  rank := B.rank
  basis := B.basis
  rotate u := B.rotate (π u)
  adjoint u j X a b v := A.adjoint u (color B (X.val a b v))
    (color B ((B.rotate (π u) j X).val a b v)) (B.adjoint (π u) j X a b v)

theorem admissible (A : Frame π) (hp : Function.Surjective π) (B : Maxwell.Coordinates h)
    (d : ℕ) (p : B.Pol) : (A.coordinates B).Admissible d p ↔ B.Admissible d p := by
  constructor
  · rintro ⟨hw, hi⟩
    refine ⟨hw, fun u X => ?_⟩
    obtain ⟨t, rfl⟩ := hp u
    exact hi t X
  · rintro ⟨hw, hi⟩
    exact ⟨hw, fun u X => hi (π u) X⟩

end Frame
end Signs
