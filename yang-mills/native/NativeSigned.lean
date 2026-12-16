import YM.Euclid.Stress

/-! Reflection-fixed lifts of the two diagonal components exchanged by a signed
permutation. All averaging takes place in a single raw coefficient space. -/
noncomputable section
namespace NativeStress
open YM

def swap : Signed := ⟨Equiv.swap (0 : Axis) timeAxis, fun _ => false⟩

variable {G : Gauge} {L : Register G} {S : Table L}

theorem raw_of_transport {R : S.Rotation} {P : DiffPlan S} {H : S.RealSpin} {E : S.Stress}
    (hr : R.Laws P H) (ht : Table.Tensorial R E) : Table.RawTensor H E := by
  intro k i j
  rw [← hr.signed]
  exact ht k.ortho i j

private theorem diagonal {H : S.RealSpin} {E : S.Stress} (h : Table.RawTensor H E)
    (k : Signed) (i : Axis) :
    S.mirror H 4 k (E i i) = E (k.perm i) (k.perm i) := by
  rw [h, Finset.sum_eq_single_of_mem (k.perm i) (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem (k.perm i) (Finset.mem_univ _)]
    · rw [Signed.matrix_at]
      cases k.flip i <;> simp
    · intro j _ hj
      simp [Signed.matrix_at, Ne.symm hj]
  · intro j _ hj
    simp [Signed.matrix_at, Ne.symm hj]

private theorem commute (u : L.Ref 4) :
    L.adj 4 0 (L.adj 4 timeAxis u) = L.adj 4 timeAxis (L.adj 4 0 u) := by
  have hm : Signed.mirror 0 * Signed.mirror timeAxis =
      Signed.mirror timeAxis * Signed.mirror 0 :=
    Signed.ext rfl (funext (by decide))
  simp only [Register.adj, LinearMap.comp_apply, Register.bar_apply, L.star_mirror, star_star]
  rw [← L.mirror_mul, hm, L.mirror_mul]

private theorem exchange (u : L.Ref 4) :
    L.adj 4 timeAxis (L.mirrorGroup 4 swap u) = L.mirrorGroup 4 swap (L.adj 4 0 u) := by
  have hm : Signed.mirror timeAxis * swap = swap * Signed.mirror 0 :=
    Signed.ext rfl (funext (by decide))
  simp only [Register.adj, LinearMap.comp_apply, Register.bar_apply, L.star_mirror]
  rw [← L.mirror_mul, hm, L.mirror_mul]

private def average (L : Register G) (i : Axis) (u : L.Ref 4) : L.Ref 4 :=
  (2 : ℂ)⁻¹ • (u + L.adj 4 i u)

private theorem fixed (i : Axis) (u : L.Ref 4) :
    L.adj 4 i (average L i u) = average L i u := by
  rw [average, map_smulₛₗ, map_add, L.reflected, add_comm]
  rw [map_inv₀, map_ofNat]

private theorem preserved {u : L.Ref 4} (hu : L.adj 4 0 u = u) :
    L.adj 4 0 (average L timeAxis u) = average L timeAxis u := by
  rw [average, map_smulₛₗ, map_add, commute, hu]
  rw [map_inv₀, map_ofNat]

private theorem projected {H : S.RealSpin} {i : Axis} {e : S.Field 4} {u : L.Ref 4}
    (he : S.adj H 4 i e = e) (hu : S.project 4 u = e) :
    S.project 4 (average L i u) = e := by
  rw [average, map_smul, map_add, ← S.adj_project H, hu, he,
    ← two_smul ℂ e, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem representatives (H : S.RealSpin) (E : S.Stress)
    (hreal : S.conj H 4 (E timeAxis timeAxis) = E timeAxis timeAxis)
    (htensor : Table.RawTensor H E) :
    ∃ a : L.Ref 4, S.project 4 a = E timeAxis timeAxis ∧
      L.adj 4 timeAxis a = a ∧
      L.adj 4 timeAxis (L.mirrorGroup 4 swap a) = L.mirrorGroup 4 swap a ∧
      S.project 4 (L.mirrorGroup 4 swap a) = E 0 0 := by
  have hfix (i : Axis) : S.adj H 4 i (E timeAxis timeAxis) = E timeAxis timeAxis := by
    rw [Table.adj, LinearMap.comp_apply, hreal]
    exact diagonal htensor (Signed.mirror i) timeAxis
  obtain ⟨u, hu⟩ := S.onto 4 (E timeAxis timeAxis)
  let a := average L timeAxis (average L 0 u)
  have ha : S.project 4 a = E timeAxis timeAxis :=
    projected (hfix timeAxis) (projected (hfix 0) hu)
  have h0 : L.adj 4 0 a = a := preserved (fixed 0 u)
  refine ⟨a, ha, fixed timeAxis _, ?_, ?_⟩
  · rw [exchange, h0]
  · rw [← S.mirror_project H, ha, diagonal htensor]
    simp [swap]

end NativeStress
