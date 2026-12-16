import ChessGrid

/-! If two configurations cover a contour by large local tests, then
one configuration and one test cover a fixed fraction of that contour.
A finite sum of the corresponding products detects this event. -/
noncomputable section
namespace Chess
open MeasureTheory Finset
open scoped Classical

variable {n : ℕ}

/-- Candidate subsets of a contour, indexed by the test used on them.
A subset lying in several contours is counted once for each test. -/
private def candidates (J : Type) [Fintype J] (R : Finset (Finset (Grid n))) :
    Finset (J × Finset (Grid n)) :=
  univ ×ˢ R.biUnion fun r => r.powerset.filter fun t => n ≤ 2 * Fintype.card J * t.card

private theorem candidates_card (J : Type) [Fintype J] {R : Finset (Finset (Grid n))}
    (hR : R.card ≤ n^2 * 16^n) (hr : ∀ r ∈ R, r.card = n) :
    (candidates J R).card ≤ Fintype.card J * 128^n := by
  rw [candidates,card_product,card_univ]
  apply Nat.mul_le_mul_left
  refine (card_biUnion_le_card_mul R _ (2^n) (fun r h => ?_)).trans ?_
  · exact (card_filter_le _ _).trans_eq (by rw [card_powerset,hr r h])
  calc
    _ ≤ (n^2 * 16^n) * 2^n := Nat.mul_le_mul_right _ hR
    _ ≤ ((2^n)^2 * 16^n) * 2^n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left n.lt_two_pow_self.le 2))
    _ = 128^n := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← mul_pow, ← mul_pow]
      rfl

private theorem candidate_size {J : Type} [Fintype J] {R : Finset (Finset (Grid n))}
    {i : J × Finset (Grid n)} (hi : i ∈ candidates J R) :
    n ≤ 2 * Fintype.card J * i.2.card := by
  obtain ⟨r,_,ht⟩ := mem_biUnion.mp (mem_product.mp hi).2
  exact (mem_filter.mp ht).2

private theorem capture {J X : Type} [Fintype J] [Nonempty J] {R : Finset (Finset (Grid n))}
    (hr : ∀ r ∈ R, r.card = n) (b : J → Grid n → X → ℝ) (z z' : X)
    (h : ∃ r ∈ R, ∀ p ∈ r, ∃ j, 1 ≤ b j p z ∨ 1 ≤ b j p z') :
    ∃ i ∈ candidates J R, (∀ p ∈ i.2, 1 ≤ b i.1 p z) ∨ (∀ p ∈ i.2, 1 ≤ b i.1 p z') := by
  obtain ⟨r,hr',h⟩ := h
  let x (a : Bool × J) := if a.1 then z else z'
  let bucket (a : Bool × J) := r.filter fun p => 1 ≤ b a.2 p (x a)
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun i => (bucket i).card) univ_nonempty
  have hs : r ⊆ univ.biUnion bucket := by
    intro p hp
    obtain ⟨j,hj|hj⟩ := h p hp
    · exact mem_biUnion.mpr ⟨(true,j),mem_univ _,mem_filter.mpr ⟨hp,hj⟩⟩
    · exact mem_biUnion.mpr ⟨(false,j),mem_univ _,mem_filter.mpr ⟨hp,hj⟩⟩
  have hm := (card_le_card hs).trans (card_biUnion_le_card_mul univ bucket (bucket a).card ha)
  rw [hr r hr',card_univ,Fintype.card_prod,Fintype.card_bool] at hm
  refine ⟨(a.2,bucket a),mem_product.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨r,hr',?_⟩⟩,?_⟩
  · exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hm⟩
  have ht (p) (hp : p ∈ bucket a) : 1 ≤ b a.2 p (x a) := (mem_filter.mp hp).2
  by_cases he : a.1 = true
  · exact Or.inl (by simpa only [x,he,if_true] using ht)
  · exact Or.inr (by simpa only [x,if_neg he] using ht)

private theorem scale (J : Type) [Fintype J] [Nonempty J] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 128*δ ≤ 1 ∧ (Fintype.card J : ℝ) * (128*δ) ≤ ε := by
  have hj : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let t := min 1 (ε / (Fintype.card J : ℝ))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hε hj)
  refine ⟨t / 128,by positivity,?_⟩
  rw [show 128 * (t/128) = t by ring, mul_comm (Fintype.card J : ℝ)]
  exact ⟨min_le_left _ _, (le_div_iff₀ hj).mp (min_le_right _ _)⟩

theorem bad (J : Type) [Fintype J] [Nonempty J] {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ, 0 < q ∧ ∀ {n : ℕ}, 1 ≤ n →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (ν : Measure X) [IsFiniteMeasure ν] {D : X → ℝ}, Continuous D → (∀ x, 0 ≤ D x) →
    ∀ {Z : ℝ}, (∫ x, D x ∂ν) = Z →
    ∀ {R : Finset (Finset (Grid n))}, R.card ≤ n^2 * 16^n → (∀ r ∈ R, r.card = n) →
    ∀ (b : J → Grid n → X → ℝ), (∀ j p, Continuous (b j p)) → (∀ j p x, 0 ≤ b j p x) →
      (∀ j (t : Finset (Grid n)), (∫ x, D x * ∏ p ∈ t, b j p x ∂ν) ≤ Z * q^t.card) →
    ∃ F : X → ℝ, Continuous F ∧ (∀ x, 0 ≤ F x) ∧ (∫ x, D x * F x ∂ν) ≤ Z * ε^n ∧
      ∀ z z', (∃ r ∈ R, ∀ p ∈ r, ∃ j, 1 ≤ b j p z ∨ 1 ≤ b j p z') → 1 ≤ F z + F z' := by
  obtain ⟨δ,hδ,hδ₁,hδε⟩ := scale J hε
  refine ⟨δ^(2 * Fintype.card J),by positivity,?_⟩
  intro n hn X _ _ _ _ ν _ D hc hd Z hZ R hR hr b hb hb' hi
  have hz : 0 ≤ Z := hZ ▸ integral_nonneg hd
  let T := candidates J R
  let term (i : J × Finset (Grid n)) (x : X) := ∏ p ∈ i.2, b i.1 p x
  let F (x : X) := ∑ i ∈ T, term i x
  have ht (i) : Continuous (term i) := continuous_finsetProd _ fun p _ => hb i.1 p
  have ht' (i) (x) : 0 ≤ term i x := prod_nonneg fun p _ => hb' i.1 p x
  have hf (x) : 0 ≤ F x := sum_nonneg fun i _ => ht' i x
  refine ⟨F,continuous_finsetSum _ (fun i _ => ht i),hf,?_,?_⟩
  · have hint (i) (_ : i ∈ T) : Integrable (fun x => D x * term i x) ν :=
      (hc.mul (ht i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm (i) (h : i ∈ T) : (∫ x, D x * term i x ∂ν) ≤ Z * δ^n := by
      refine (hi i.1 i.2).trans (mul_le_mul_of_nonneg_left ?_ hz)
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hδ.le (by linarith) (candidate_size h)
    have hT : (T.card : ℝ) ≤ (Fintype.card J : ℝ) * 128^n := by
      exact_mod_cast candidates_card J hR hr
    unfold F
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ hint]
    calc
      _ ≤ ∑ _i ∈ T, Z * δ^n := sum_le_sum hm
      _ = (T.card : ℝ) * (Z * δ^n) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ((Fintype.card J : ℝ) * 128^n) * (Z * δ^n) :=
        mul_le_mul_of_nonneg_right hT (by positivity)
      _ = Z * ((Fintype.card J : ℝ) * (128*δ)^n) := by rw [mul_pow]; ring
      _ ≤ Z * ((Fintype.card J : ℝ) * (128*δ))^n := by
        have hj : 1 ≤ (Fintype.card J : ℝ) := by
          exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
        rw [mul_pow (Fintype.card J : ℝ)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hz
        simpa only [pow_one] using pow_le_pow_right₀ hj hn
      _ ≤ Z * ε^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hδε n) hz
  · intro z z' h
    obtain ⟨i,hi',hz'⟩ := capture hr b z z' h
    have hl (x) (hx : ∀ p ∈ i.2, 1 ≤ b i.1 p x) : 1 ≤ F x :=
      (one_le_prod hx).trans (single_le_sum (f:=fun j => term j x) (fun j _ => ht' j x) hi')
    rcases hz' with hm | hm
    · exact (hl z hm).trans (le_add_of_nonneg_right (hf z'))
    · exact (hl z' hm).trans (le_add_of_nonneg_left (hf z))

end Chess
