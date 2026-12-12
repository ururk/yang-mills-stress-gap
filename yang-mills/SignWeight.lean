import SignBase

/-! Every attainable plaquette pattern has the same number of preimages.
The flat pattern gives a lower bound, and summing over all patterns
independently gives an upper bound. -/

noncomputable section
namespace Signs
open YangMills (Axis Directions)
open Rect (Size Site)
open scoped Classical WilsonCut

private lemma weight_pos {l : Size} {z : ℝ} (hz : 0 < z) (b : Pattern l) :
    0 < weight z b := by
  refine Finset.prod_pos fun p _ => ?_
  split <;> positivity

private lemma sum_pos (l : Size) {z : ℝ} (hz : 0 < z) :
    0 < ∑ a : Links l, weight z (flux l a) :=
  Finset.sum_pos (fun _ _ => weight_pos hz _) Finset.univ_nonempty

theorem partition_pos (l : Size) {z : ℝ} (hz : 0 < z) : 0 < partition l z :=
  div_pos (sum_pos l hz) (Nat.cast_pos.mpr Fintype.card_pos)

private def count {l : Size} (b : Pattern l) : ℕ :=
  Nat.card {a : Links l // flux l a = b}

private lemma count_le {l : Size} (b : Pattern l) :
    count b ≤ Nat.card (flux l).ker := by
  by_cases h : ∃ a, flux l a = b
  · obtain ⟨a,rfl⟩ := h
    exact (Nat.card_congr ((flux l).fiberEquivKer a)).le
  · have he : IsEmpty {a : Links l // flux l a = b} :=
      ⟨fun a => h ⟨a.val,a.property⟩⟩
    simp [count]

private lemma over_patterns (l : Size) (z : ℝ) :
    (∑ a : Links l, weight z (flux l a)) =
      ∑ b : Pattern l, (count b : ℝ) * weight z b := by
  rw [← Fintype.sum_fiberwise' (flux l) (weight z)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count, Nat.card_eq_fintype_card]

private lemma all_patterns (l : Size) (z : ℝ) :
    (∑ b : Pattern l, weight z b) = (1+z)^(Fintype.card (Site l)*6) := by
  have htwo : (∑ j : ZMod 2, if j = 0 then (1 : ℝ) else z) = 1 + z := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0,1} by decide]
    simp
  have hs : Fintype.card Directions = 6 := by decide
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ : Site l × Directions => ZMod 2)
    (fun _ j => if j = 0 then (1 : ℝ) else z)]
  simp only [htwo, Finset.prod_const, Finset.card_univ, Fintype.card_prod, hs]

private lemma link_card (l : Size) :
    Fintype.card (Links l) = 2^(Fintype.card (Site l)*4) := by
  unfold Links
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Site l), Nat.card_eq_fintype_card (α := Axis)]
  rw [show Fintype.card Axis = 4 from Fintype.card_fin 4]

private lemma weight_bounds (l : Size) {z : ℝ} (hz : 0 < z) :
    (Nat.card (flux l).ker : ℝ) ≤ (∑ a : Links l, weight z (flux l a)) ∧
    (∑ a : Links l, weight z (flux l a)) ≤
      (Nat.card (flux l).ker : ℝ) * (1+z)^(Fintype.card (Site l)*6) := by
  rw [over_patterns]
  constructor
  · have h0 : count (0 : Pattern l) = Nat.card (flux l).ker := rfl
    have hw : weight z (0 : Pattern l) = 1 := by simp [weight]
    have h := Finset.single_le_sum (f := fun b : Pattern l => (count b : ℝ) * weight z b)
      (fun b _ => mul_nonneg (Nat.cast_nonneg _) (weight_pos hz b).le) (Finset.mem_univ 0)
    rwa [h0,hw,mul_one] at h
  · rw [← all_patterns, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_le b)) (weight_pos hz b).le

theorem cost (l : Rect.Size) {z : ℝ} (hz : 0 < z)
    (h : Nat.card (flux l).ker = 2^(Fintype.card (Rect.Site l) + 3)) :
    0 ≤ Real.log (partition l z) - (3-3*(Fintype.card (Rect.Site l):ℝ))*Real.log 2 ∧
    Real.log (partition l z) - (3-3*(Fintype.card (Rect.Site l):ℝ))*Real.log 2 ≤
      6*(Fintype.card (Rect.Site l):ℝ)*z := by
  let V := Fintype.card (Site l)
  let S := ∑ a : Links l, weight z (flux l a)
  have hs : 0 < S := sum_pos l hz
  have hb := weight_bounds l hz
  rw [h, Nat.cast_pow, Nat.cast_ofNat] at hb
  have he : Real.log (partition l z) - (3-3*(V:ℝ))*Real.log 2 =
      Real.log S - Real.log ((2:ℝ)^(V+3)) := by
    change Real.log (S / (Fintype.card (Links l) : ℝ)) - _ = _
    rw [link_card, Nat.cast_pow, Nat.cast_ofNat, Real.log_div hs.ne' (by positivity),
      Real.log_pow, Real.log_pow]
    unfold V
    push_cast
    ring
  rw [he]
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log (by positivity) hb.1)
  · have hu := Real.log_le_log hs hb.2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow (1+z)] at hu
    have hl : Real.log (1+z) ≤ z := by
      simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1+z)
    have hl' := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ V*6 by positivity)
    unfold V at *
    push_cast at hu
    linarith

end Signs
