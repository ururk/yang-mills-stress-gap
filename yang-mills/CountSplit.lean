import ThermalBound

/-! Separate the few large transfer eigenvalues using the traces at two
shorter lengths. The complement enters through its total thermal weight. -/
noncomputable section
namespace Count
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

def total (a : ι → ℝ) (j : ℕ) := ∑ i, a i ^ j

def factor (H : ℕ) (x y : ℝ) := x^(H-4) * (x-y)^2

private theorem cutoff (a : ι → ℝ) {H t : ℕ} (hH : H ≠ 0) (ht : 2*t ≤ H)
    (ha : ∀ i, 0 ≤ a i) {q Q ε : ℝ} (hq : 0 < q)
    (hz : 0 < total a H) (hu : (total a t)^2 ≤ Q * total a (2*t))
    (htail : Q * q^(H-2*t) ≤ ε^2) :
    ∃ M : ℝ, 0 < M ∧
      ((univ.filter (fun i => q^2 * M ≤ a i)).card:ℝ) * q^(4*t) ≤ Q ∧
      (∑ i, if a i < q*M then a i^H else 0) ≤ ε^2 * total a H := by
  obtain ⟨k, hk⟩ : ∃ i, 0 < a i := by
    by_contra! hn
    have he : total a H = 0 := by
      simp [total,fun i => le_antisymm (hn i) (ha i),hH]
    exact hz.ne' he
  have : Nonempty ι := ⟨k⟩
  obtain ⟨m,_,hm⟩ := exists_max_image univ a univ_nonempty
  let M := a m
  have hM : 0 < M := hk.trans_le (hm k (mem_univ _))
  have hval (j : ℕ) : M^j ≤ total a j :=
    single_le_sum (f:=fun i => a i ^ j) (fun i _ => pow_nonneg (ha i) _) (mem_univ m)
  have hpos (j : ℕ) : 0 < total a j := (pow_pos hM _).trans_le (hval j)
  have hQ : 0 < Q := pos_of_mul_pos_left ((sq_pos_of_pos (hpos t)).trans_le hu)
    (hpos (2*t)).le
  have h2 : total a (2*t) ≤ M^t * total a t := by
    unfold total
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [two_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i) (hm i hi) _) (pow_nonneg (ha i) _)
  have h1 : total a t ≤ Q * M^t := by
    apply le_of_mul_le_mul_right _ (hpos t)
    rw [← sq,mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left h2 hQ.le)
  have h3 : total a (2*t) ≤ Q * M^(2*t) :=
    h2.trans ((mul_le_mul_of_nonneg_left h1 (pow_pos hM _).le).trans_eq (by
      rw [two_mul,pow_add]
      ring))
  refine ⟨M,hM,?_,?_⟩
  · let S := univ.filter (fun i => q^2 * M ≤ a i)
    apply le_of_mul_le_mul_right _ (pow_pos hM (2*t))
    calc
      _ = ∑ _ ∈ S, (q^2 * M)^(2*t) := by
        rw [sum_const,nsmul_eq_mul,mul_pow,← pow_mul,show 2 * (2*t) = 4*t by omega,mul_assoc]
      _ ≤ ∑ i ∈ S, a i^(2*t) := sum_le_sum fun i hi =>
        pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2 _
      _ ≤ total a (2*t) := sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun i _ _ => pow_nonneg (ha i) _)
      _ ≤ _ := h3
  calc
    _ ≤ (q*M)^(H-2*t) * total a (2*t) := by
      unfold total
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      split_ifs with h
      · calc
          a i^H = a i^(H-2*t) * a i^(2*t) := by rw [← pow_add,Nat.sub_add_cancel ht]
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i) h.le _) (pow_nonneg (ha i) _)
      exact mul_nonneg (by positivity) (pow_nonneg (ha i) _)
    _ ≤ (q*M)^(H-2*t) * (Q * M^(2*t)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = Q * q^(H-2*t) * M^H := by
      rw [mul_pow,show M^H = M^(H-2*t) * M^(2*t) by rw [← pow_add,Nat.sub_add_cancel ht]]
      ring
    _ ≤ _ := mul_le_mul htail (hval H) (pow_pos hM _).le (sq_nonneg _)

private def light (H : ℕ) (q M x : ℝ) := if x < q*M then x^(H-2) else 0

private def top (H : ℕ) (q M x y : ℝ) :=
  if q^2*M ≤ x ∧ q^2*M ≤ y then factor H x y else 0

private def share (H n : ℕ) (q M x y : ℝ) :=
  q^(n-1)*x^(H-2) + light H q M x + top H q M x y

private theorem ordered {H n i j : ℕ} (he : i+j = H-4) (hH : 4 ≤ H) (hj : n-1 ≤ j)
    {q M x y : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hy : 0 ≤ y) (hxy : y ≤ x) :
    x^i * y^j * (x-y)^2 ≤ share H n q M x y + share H n q M y x := by
  have hx := hy.trans hxy
  have hp (u v : ℝ) (hu : 0 ≤ u) : 0 ≤ top H q M u v := by
    unfold top factor
    split <;> positivity
  have hl (u : ℝ) (hu : 0 ≤ u) : 0 ≤ light H q M u := by
    unfold light
    split <;> positivity
  have hy' : 0 ≤ share H n q M y x :=
    add_nonneg (add_nonneg (by positivity) (hl y hy)) (hp y x hy)
  refine le_trans ?_ (le_add_of_nonneg_right hy')
  have hs : (x-y)^2 ≤ x^2 := pow_le_pow_left₀ (sub_nonneg.mpr hxy) (sub_le_self x hy) _
  have hpow : x^i*x^j*x^2 = x^(H-2) := by rw [← pow_add,← pow_add,show i+j+2=H-2 by omega]
  unfold share
  by_cases h : y ≤ q*x
  · refine le_trans ?_ (le_add_of_nonneg_right (hp x y hx))
    refine le_trans ?_ (le_add_of_nonneg_right (hl x hx))
    calc
      _ ≤ x^i * (q*x)^j * x^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h _) (by positivity)) hs
          (sq_nonneg _) (by positivity)
      _ = q^j * x^(H-2) := by rw [mul_pow,← hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hq' hj) (by positivity)
  have hfac : x^i * y^j * (x-y)^2 ≤ factor H x y := by
    unfold factor
    rw [← he,pow_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy _) (by positivity)) (sq_nonneg _)
  by_cases hm : x < q*M
  · refine le_trans ?_ (le_add_of_nonneg_right (hp x y hx))
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [light,if_pos hm,← hpow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy _) (by positivity)) hs
      (sq_nonneg _) (by positivity)
  have hyq : q^2*M ≤ y := by
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_of_not_gt hm) hq.le).trans (le_of_not_ge h)
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (by positivity) (hl x hx)))
  rw [top,if_pos (And.intro (hyq.trans hxy) hyq)]
  exact hfac

private theorem rows (a W : ι → ℝ) {H : ℕ} (hH : 4 ≤ H) (ha : ∀ i, 0 ≤ a i)
    {q M ε : ℝ} (he : 0 < ε)
    (ht : (∑ i, if a i < q*M then a i^H else 0) ≤ ε^2 * total a H) :
    2 * (∑ i, W i * light H q M (a i)) ≤
      ε * ((∑ i, W i ^ 2 * a i ^ (H-4)) + total a H) := by
  apply le_of_mul_le_mul_left _ he
  calc
    _ ≤ ε^2 * (∑ i, W i ^ 2 * a i ^ (H-4)) + ∑ i, if a i < q*M then a i^H else 0 := by
      simp only [mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have h := ha i
      unfold light
      split_ifs
      · have e2 : a i^(H-2) = a i^(H-4)*a i^2 := by rw [← pow_add,show H-4+2 = H-2 by omega]
        have e4 : a i^H = a i^(H-4)*a i^4 := by rw [← pow_add,show H-4+4 = H by omega]
        rw [e2,e4]
        linarith only [mul_nonneg (pow_nonneg h (H-4)) (sq_nonneg (ε*W i - a i^2))]
      simp only [mul_zero,add_zero]
      positivity
    _ ≤ ε^2 * (∑ i, W i ^ 2 * a i ^ (H-4)) + ε^2 * total a H := add_le_add_right ht _
    _ = _ := by ring

private theorem sum_top (a : ι → ℝ) (w : ι → ι → ℝ) (H : ℕ) (q M : ℝ) :
    let S := univ.filter (fun i => q^2*M ≤ a i)
    (∑ i, ∑ j, w i j * top H q M (a i) (a j)) =
      ∑ i ∈ S, ∑ j ∈ S, w i j * factor H (a i) (a j) := by
  dsimp only
  simp only [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : q^2*M ≤ a i
  · simp [top,h,mul_ite]
  simp [top,h]

theorem split (a : ι → ℝ) {H n t : ℕ}
    (hn : 1 ≤ n) (h : 2*(n+2) ≤ H) (ht : 2*t ≤ H) (ha : ∀ i, 0 ≤ a i)
    {q Q ε : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (he : 0 < ε)
    (hz : 0 < total a H) (hu : (total a t)^2 ≤ Q * total a (2*t))
    (htail : Q * q^(H-2*t) ≤ ε^2) :
    ∃ S : Finset ι, (S.card:ℝ) * q^(4*t) ≤ Q ∧
      ∀ w : ι → ι → ℝ, (∀ i j, 0 ≤ w i j) → (∀ i j, w i j = w j i) →
      Thermal.curvature (Thermal.pair H a w) n ≤
        2 * q^(n-1) * Thermal.pair H a w 1 + ε*(Thermal.cost H a w + total a H) +
        2*(∑ i ∈ S, ∑ j ∈ S, w i j * factor H (a i) (a j)) := by
  obtain ⟨M,_,hm,hl⟩ := cutoff a (by omega : H ≠ 0) ht ha hq hz hu htail
  refine ⟨_,hm,?_⟩
  intro w hw hs
  have hr := rows a (fun i => ∑ j, w i j) (by omega : 4 ≤ H) ha he hl
  let F i j := share H n q M (a i) (a j)
  have hp (i j : ι) : a i^(H-n-3) * a j^(n-1) * (a i-a j)^2 ≤ F i j + F j i := by
    rcases le_total (a j) (a i) with hji|hij
    · exact ordered (by omega) (by omega) le_rfl hq hq' (ha j) hji
    rw [mul_comm (a i^(H-n-3)),show (a i-a j)^2 = (a j-a i)^2 by ring,add_comm (F i j)]
    exact ordered (by omega) (by omega) (by omega) hq hq' (ha i) hij
  have hs' : (∑ i, ∑ j, w i j * F j i) = ∑ i, ∑ j, w i j * F i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  rw [Thermal.curvature_pair a w hn h]
  calc
    _ ≤ ∑ i, ∑ j, w i j * (F i j + F j i) := sum_le_sum fun i _ =>
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp i j) (hw i j)
    _ = 2 * (∑ i, ∑ j, w i j * F i j) := by
      simp only [mul_add,sum_add_distrib,hs',two_mul]
    _ ≤ _ := by
      have row (f : ι → ℝ) : (∑ i, ∑ j, w i j * f i) = ∑ i, (∑ j, w i j) * f i := by
        simp only [sum_mul]
      unfold F share
      simp only [mul_add,sum_add_distrib]
      rw [sum_top,row,row,Thermal.initial]
      have main : (∑ i, (∑ j, w i j) * (q^(n-1) * a i^(H-2))) =
          q^(n-1) * (∑ i, (∑ j, w i j) * a i^(H-2)) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => mul_left_comm _ _ _
      rw [main]
      unfold Thermal.cost
      linarith only [hr]

end Count
