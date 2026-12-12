import Rectangle
import RealEdge
import PacketFourier
import Charge
import SpaceSlice
import SliceOrder

/-!
The analytic obstruction. A thick light cone in spacetime and the indicated
two frequency regions force the constant spatial integral to vanish.
-/
noncomputable section
namespace StressGap
open Filter MeasureTheory

theorem scale_lt {μ : ℝ} (hμ : 0 < μ) : scale μ < μ :=
  div_lt_self hμ (Real.one_lt_cosh.mpr (by norm_num : (10:ℝ) ≠ 0))

theorem real_frequency_bound {F : Slice} {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (order : UniformOrder F μ) (hs : Supported F μ (scale μ)) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, |p| ≤ μ → ‖gauss F μ N (p:ℂ)‖ ≤
      Real.exp ((N:ℝ) * (-(μ - scale μ + |p|)^2/2 + ε)) := by
  let δ := min ((μ - scale μ) / 2) (ε / (8*μ))
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr (scale_lt hμ))) (by positivity)
  have hd : 2*δ ≤ μ - scale μ := by
    linarith [show δ ≤ (μ - scale μ)/2 from min_le_left _ _]
  have he : 4*μ*δ ≤ ε/2 := by
    have hx := (le_div_iff₀ (by positivity : 0 < 8*μ)).mp
      (show δ ≤ ε/(8*μ) from min_le_right _ _)
    linarith
  obtain ⟨d, C, hc, h⟩ := order
  obtain ⟨B, hb, hj⟩ := cut_packet_jets hδ d
  have hsmall := absorb_powers (C * B * Real.exp (2*μ^2)) (d+1) (half_pos hε)
  filter_upwards [hsmall, eventually_ge_atTop 1] with N hN hn
  intro p hp
  let r := μ - scale μ + |p|
  have hr : 2*δ ≤ r := hd.trans (le_add_of_nonneg_right (abs_nonneg _))
  have hu : r ≤ 2*μ := by unfold r; linarith [scale_pos hμ]
  have hrapid := rapid_packet hn
  have eq := hs p hp (packet N) (cut δ r * packet N) hrapid (cut_rapid hδ r hrapid) (by
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have hx' : r - δ ≤ |x| := by
      rcases hx with hleft | hright
      · unfold r
        linarith [neg_le_abs x]
      · linarith [le_abs_self x]
    rw [Pi.mul_apply, cut_one hδ hr hx', one_mul])
  refine (gauss_le_pairing F μ p hn).trans ?_
  rw [eq]
  refine (mul_le_mul_of_nonneg_left
    (h p hp _ (cut_rapid hδ r hrapid) _ (by positivity) (hj r hr N hn))
    (Nat.cast_nonneg N)).trans ?_
  have hx := Real.exp_le_exp.mpr (edge_loss hδ hr hu he N)
  rw [Real.exp_add] at hx
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx (by positivity)) hc) (Nat.cast_nonneg N)).trans ?_
  calc
    _ = (C * B * Real.exp (2*μ^2) * (N:ℝ)^(d+1)) *
        Real.exp (N * (-r^2/2+ε/2)) := by ring
    _ ≤ Real.exp ((N:ℝ)*(ε/2)) * Real.exp (N * (-r^2/2+ε/2)) :=
      mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; unfold r; congr 1; ring

theorem zero_charge {F : Slice} {μ : ℝ} (hμ : 0 < μ)
    (hc : Causal F) (order : UniformOrder F μ) (hs : Supported F μ (scale μ))
    {c : ℂ} (he : ∀ s, F s 0 = c) : c = 0 := by
  by_contra hn
  let ε := μ * scale μ / 2
  have hε : 0 < ε := half_pos (mul_pos hμ (scale_pos hμ))
  obtain ⟨N, hN, hu, hr, hl⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hc.gauss_bound hμ hε).and ((real_frequency_bound hμ hε order hs).and
      (center_lower hn he μ)))).exists
  have hnt : (0:ℝ) < N := by exact_mod_cast hN
  have hmax := maximum hμ hnt (hc.gauss_entire μ hN) hu hr
  have h := Real.exp_le_exp.mp (hl.trans hmax)
  have := le_of_mul_le_mul_left h hnt
  unfold ε at *
  linarith

/-- The causal and tempered bounds are consequences of compact propagation
and the polynomial estimate on K. No estimate on its Gaussian is assumed. -/
theorem obstruction {K : ℝ × YangMills.Space → ℂ} {μ : ℝ} (hμ : 0 < μ)
    (h : LightCone K) (hs : Supported (spatialSlice K) μ (scale μ))
    {c : ℂ} (he : ∀ s : ℝ, (∫ x, K (s,x)) = c) : c = 0 := by
  obtain ⟨C, d, hc, hp⟩ := h.real_polynomial
  refine zero_charge hμ h.causal (polynomial_order (d := d) hc (fun s p _ => hp s p)) hs ?_
  intro s
  rw [spatialSlice_zero, he]

end StressGap
