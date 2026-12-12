import SignCompare

/-! The sign contribution survives even when the cube size varies with
the cutoff. Omitting it is valid for the three-length criterion. -/
noncomputable section
namespace Signs
open MeasureTheory Filter YangMills YangMills.Wilson Pressure WilsonStrip Physical
open scoped Topology WilsonCut

variable {g h : GaugeGroup} {c r : ℝ} (S : Split g h c r)
    (ν : Measure h.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

include S ν in
theorem floor_bound (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (β : ℝ) {t : ℕ} (ht : 2 ≤ t) :
    45 * Real.log 2 - 96 * (2*(t:ℝ))^4 * Real.exp (-r*β) ≤ Physical.drop μ β t := by
  have h₁ := (log_split S μ ν β 1 (x := cube t) (fun _ => ht)).1
  have h₂ := (log_split S μ ν β 1 (x := cube (2*t)) (fun _ => show 2 ≤ 2*t by omega)).2
  have h₃ := delta_pos (Rect.pressure_law ν (c*β) 1) ht
  rw [cube_delta _ ht] at h₃
  have hv (m : ℕ) : vol (cube m) = (m:ℝ)^4 := by simp [vol,cube]
  simp only [hv, Nat.cast_mul, Nat.cast_ofNat, show (1 : ℕ+).val = 1 from rfl, Nat.cast_one, one_pow, one_mul]
    at h₁ h₂
  unfold Physical.drop test
  linarith only [h₁,h₂,h₃]

variable {B : Maxwell.Reference g} {C : WilsonFamily g} (W : WilsonData B C)
    (hr : 0 < r) (hs : 4 < r * (2 * wilsonOneLoop B))

include S ν W hr hs in
theorem floor_uniform (p : ℕ) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ t : ℕ, 2 ≤ t → (t:ℝ) ≤ K * (C.denominator N).val →
      45 * Real.log 2 - ε < Physical.drop C.haar (C.beta N p) t := by
  let _ := C.probability
  let _ := C.invariantHaar
  have hm := (suppression W hr hs p).const_mul (96 * (2*K)^4)
  rw [mul_zero] at hm
  filter_upwards [hm.eventually (gt_mem_nhds he)] with N hn t ht hu
  apply lt_of_lt_of_le _ (floor_bound S ν C.haar (C.beta N p) ht)
  apply sub_lt_sub_left
  apply lt_of_le_of_lt _ hn
  have hl : 2*(t:ℝ) ≤ 2*K*(C.denominator N).val := by linarith
  calc
    _ ≤ 96 * (2*K*(C.denominator N).val)^4 * Real.exp (-r*C.beta N p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hl 4) (by norm_num)) (Real.exp_pos _).le
    _ = _ := by ring

include S ν W hr hs in
theorem no_bounded_test (p : ℕ) (K : ℝ) :
    ∀ᶠ N in atTop, ¬PassAt C.haar (C.beta N p) (C.denominator N) K := by
  have he := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at he
  filter_upwards [floor_uniform S ν W hr hs p K (show (0:ℝ) < 1 by norm_num)] with N hn
  rintro ⟨t,ht,hu,hb⟩
  linarith [hn t ht hu]

include S ν W hr hs in
theorem no_direct {s : ℕ} (h₂ : 2 ≤ s) : ¬ Direct C s := by
  intro hpass
  obtain ⟨p,hp⟩ := hpass.exists
  obtain ⟨N,hn,hn'⟩ := (hp.and_eventually (no_bounded_test S ν W hr hs p s)).exists
  unfold boxes at hn
  rw [scale_test C.haar (C.beta N p) (C.denominator N) h₂] at hn
  exact hn' ⟨s*(C.denominator N).val,h₂.trans (Nat.le_mul_of_pos_right _ (C.denominator N).property),
    (Nat.cast_mul _ _).le,hn⟩

include S W hr hs in
theorem transfer_test {K : ℝ}
    (hpass : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      PassAt ν (c*C.beta N p) (C.denominator N) K) : Tracks C K := by
  refine ⟨h,ν,inferInstance,inferInstance,hpass.mono ?_⟩
  intro p hp ε he
  exact (hp.and_eventually (fits S ν W hr hs p ((C.period p).val / 2) he)).mono
    fun N hN => ⟨c*C.beta N p,C.denominator N,hN⟩

end Signs
