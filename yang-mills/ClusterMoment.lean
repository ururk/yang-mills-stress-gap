import Mathlib

/-! A fourth-moment estimate around an integer total mass. When the
second moment is close to that mass, the small entries have quadratically
small second moment. At most k large entries remain. -/
namespace Cluster
open Finset

variable {ι : Type} [Fintype ι]

private theorem polynomial (u : ι → ℝ) (a b : ℝ) :
    (∑ i, u i * (a*u i - b)^2 * (a*u i + 2*b)) =
      a^3 * (∑ i, (u i)^4) - 3*a*b^2 * (∑ i, (u i)^2) + 2*b^3 * (∑ i, u i) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem moments_le (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) {K s r : ℝ} (hk : 0 < K)
    (hn : ∑ i, u i = K) (hs : ∑ i, (u i)^2 = s) (hr : ∑ i, (u i)^4 = r)
    (h : K*r < s^2) : s ≤ K ∧ r ≤ s := by
  have hs0 : 0 ≤ s := hs ▸ sum_nonneg fun _ _ => sq_nonneg _
  have he := polynomial u K s
  rw [hn,hs,hr] at he
  have hp : 0 ≤ K^3*r - 3*K*s^2*s + 2*s^3*K := by
    rw [← he]
    exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hu i) (sq_nonneg _))
      (add_nonneg (mul_nonneg hk.le (hu i)) (by positivity))
  have hsK : s ≤ K := by
    by_contra! hc
    have ht := mul_lt_mul_of_pos_left h (sq_pos_of_pos hk)
    have hw := mul_lt_mul_of_pos_left hc (show 0 < K*s^2 by
      have := hk.trans hc
      positivity)
    linarith only [hp,ht,hw]
  refine ⟨hsK, le_of_mul_le_mul_left ?_ hk⟩
  exact h.le.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hsK hs0)

private theorem high_card (k : ℕ+) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hn : ∑ i, u i = (k.val:ℝ)) (H : Finset ι)
    (hh : ∀ i ∈ H, (k.val:ℝ) < ((k.val:ℝ)+1)*u i) : H.card ≤ k.val := by
  by_contra! hc
  have hp : H.Nonempty := card_pos.mp (k.property.trans hc)
  have hl : (k.val:ℝ)+1 ≤ H.card := by exact_mod_cast hc
  have hk : 0 ≤ (k.val:ℝ) := by positivity
  have hn' : ∑ i ∈ H, u i ≤ (k.val:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun i _ _ => hu i)).trans_eq hn
  have hm := sum_lt_sum_of_nonempty hp hh
  rw [sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hm
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hn' (by positivity :
    0 ≤ (k.val:ℝ)+1)).trans (mul_le_mul_of_nonneg_right hl hk))) hm

private theorem low_entry {K x : ℝ} (hx : 0 ≤ x) (h : (K+1)*x ≤ K) :
    2*x ≤ (K+1)^2 * (x * (x-1)^2 * (x+2)) := by
  have hs : 1 ≤ ((K+1)*(1-x))^2 := one_le_pow₀ (by linarith only [h])
  calc
    _ ≤ 2*x * ((K+1)*(1-x))^2 := le_mul_of_one_le_right (by positivity) hs
    _ ≤ _ := by nlinarith only [sq_nonneg (x*(K+1)*(x-1))]

private theorem low_mass (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) {K s r : ℝ}
    (hn : ∑ i, u i = K) (hs : ∑ i, (u i)^2 = s) (hr : ∑ i, (u i)^4 = r)
    (hrs : r ≤ s) (L : Finset ι) (hl : ∀ i ∈ L, (K+1)*u i ≤ K) :
    ∑ i ∈ L, u i ≤ (K+1)^2 * (K-s) := by
  let f (i : ι) := u i * (u i-1)^2 * (u i+2)
  have he : ∑ i, f i = r - 3*s + 2*K := by
    simpa only [f,hn,hs,hr,one_mul,mul_one,one_pow] using polynomial u 1 1
  have hf (i : ι) : 0 ≤ f i :=
    mul_nonneg (mul_nonneg (hu i) (sq_nonneg _)) (by linarith only [hu i])
  have hm : 2 * (∑ i ∈ L, u i) ≤ (K+1)^2 * (2*(K-s)) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ L, (K+1)^2 * f i := sum_le_sum fun i hi => low_entry (hu i) (hl i hi)
      _ = _ * (∑ i ∈ L, f i) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun i _ _ => hf i)).trans
          (by linarith only [he,hrs])) (sq_nonneg _)
  linarith only [hm]

theorem moment (k : ℕ+) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hn : ∑ i, u i = (k.val:ℝ)) :
    let s := ∑ i, (u i)^2
    let r := ∑ i, (u i)^4
    s^2 - (k.val:ℝ)*r ≤ 2*(k.val:ℝ)*((k.val:ℝ)+1)^4*((k.val:ℝ)-s)^2 := by
  classical
  intro s r
  let K := (k.val:ℝ)
  have hk : 0 < K := Nat.cast_pos.mpr k.property
  by_cases hh : s^2 ≤ K*r
  · exact (sub_nonpos.mpr hh).trans (by positivity)
  obtain ⟨hs,hr⟩ := moments_le u hu hk hn (s:=s) (r:=r) rfl rfl (lt_of_not_ge hh)
  let H := univ.filter fun i => K < (K+1)*u i
  have hc : (H.card:ℝ) ≤ K := Nat.cast_le.mpr
    (high_card k u hu hn H (fun i hi => (mem_filter.mp hi).2))
  have hl : ∀ i ∈ Hᶜ, (K+1)*u i ≤ K := by
    intro i hi
    exact le_of_not_gt fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i,h⟩)
  have hlo := low_mass u hu hn (s:=s) (r:=r) rfl rfl hr Hᶜ hl
  let x := ∑ i ∈ H, (u i)^2
  let y := ∑ i ∈ Hᶜ, (u i)^2
  have hy : 0 ≤ y := sum_nonneg fun _ _ => sq_nonneg _
  have hxy : x + y = s := sum_add_sum_compl H (fun i => (u i)^2)
  have hx : x^2 ≤ K*r := by
    have ht : x^2 ≤ (H.card:ℝ) * ∑ i ∈ H, (u i)^4 := by
      refine (sq_sum_le_card_mul_sum_sq (s:=H) (f:=fun i => (u i)^2)).trans_eq ?_
      exact congrArg (fun z : ℝ => (H.card:ℝ) * z)
        (sum_congr rfl fun i _ => show ((u i)^2)^2 = (u i)^4 by ring)
    exact ht.trans (mul_le_mul hc
      (sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun i _ _ => by positivity))
      (sum_nonneg (fun i _ => by positivity)) hk.le)
  have hy' : y ≤ (K+1)^4 * (K-s)^2 := by
    refine (sum_sq_le_sq_sum_of_nonneg (s:=Hᶜ) (f:=u) (fun i _ => hu i)).trans ?_
    refine (pow_le_pow_left₀ (sum_nonneg (fun i _ => hu i)) hlo 2).trans_eq ?_
    rw [mul_pow, ← pow_mul]
  change s^2 - K*r ≤ 2*K*(K+1)^4*(K-s)^2
  have hxs : s^2 = (x+y)^2 := congrArg (· ^ 2) hxy.symm
  have hys := mul_le_mul_of_nonneg_left hs hy
  rw [← hxy] at hys
  linarith only [hxs,hx,hys,sq_nonneg y,mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ 2*K)]

end Cluster
