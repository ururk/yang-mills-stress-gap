import Detection
import Probe

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology InnerProductSpace

noncomputable section
namespace Spectral
variable {H : HilbertSpace} {L : FieldLabels}

abbrev Word (L : FieldLabels) := List (L.carrier × TestFunction)

def boundedWord (T : WightmanTheory H L) (w : Word L) : H.carrier :=
  let v := (T.fields.vector w).1
  ((1 + ‖v‖ : ℝ) : ℂ)⁻¹ • v

lemma boundedWord_le (T : WightmanTheory H L) (w : Word L) :
    ‖boundedWord T w‖ ≤ 1 := by
  dsimp only [boundedWord]
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_one]
  linarith

lemma word_witness (T : WightmanTheory H L) (h : T.W1)
    (P : H.Operator) (hp : P ≠ 0) :
    ∃ w : Word L, P (boundedWord T w) ≠ 0 := by
  by_contra! h0
  have hk : T.fields.domain ≤ LinearMap.ker P.toLinearMap := by
    rw [h.domain.cyclicVacuum, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have hw := h0 w
    dsimp only [boundedWord] at hw
    rw [map_smul, smul_eq_zero] at hw
    exact hw.resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
  have hs := closure_minimal (show (T.fields.domain : Set H.carrier) ⊆
    (LinearMap.ker P.toLinearMap : Set H.carrier) from hk) P.isClosed_ker
  exact hp (ContinuousLinearMap.ext fun x => hs (h.domain.denseDomain x))

/-- v₀ is a fixed field word. All other words may be chosen independently. -/
def coefficients (T : WightmanTheory H L) (w₀ : Word L) (w : ℕ → Word L) : ℕ → H.carrier
  | 0 => boundedWord T w₀
  | n + 1 => boundedWord T (w n)

lemma coeff_le (T : WightmanTheory H L) (w₀ : Word L) (w : ℕ → Word L) :
    ∀ n, ‖coefficients T w₀ w n‖ ≤ 1
  | 0 => boundedWord_le T w₀
  | n + 1 => boundedWord_le T (w n)

def packet (T : WightmanTheory H L) (w₀ : Word L) (w : ℕ → Word L) (z : ℂ) : H.carrier :=
  ∑' n : ℕ, z ^ n • coefficients T w₀ w n

lemma packet_summable (T : WightmanTheory H L) (w₀ : Word L) (w : ℕ → Word L)
    {z : ℂ} (hz : ‖z‖ < 1) : Summable fun n : ℕ => z ^ n • coefficients T w₀ w n :=
  Probe.summable_probe _ (coeff_le T w₀ w) hz

def good (T : WightmanTheory H L) (w₀ : Word L) (w : ℕ → Word L) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ passes T.energyMomentum (packet T w₀ w z)}

/-- For any anchor we can make the tail detect every required band, with only
countably many exceptional parameters in the disk. W1 supplies the words. -/
theorem universal_tail (T : WightmanTheory H L) (h : T.W1) :
    ∃ w : ℕ → Word L, ∀ w₀ : Word L,
      {z : ℂ | ‖z‖ < 1 ∧ ¬ detects T.energyMomentum (packet T w₀ w z)}.Countable := by
  classical
  let P := fun n => T.energyMomentum.projection (regions n)
  have hchoice : ∀ n, ∃ w : Word L, P n ≠ 0 → P n (boundedWord T w) ≠ 0 := by
    intro n
    by_cases hn : P n = 0
    · exact ⟨[], fun hh => (hh hn).elim⟩
    obtain ⟨w, hw⟩ := word_witness T h (P n) hn
    exact ⟨w, fun _ => hw⟩
  choose w hw using hchoice
  refine ⟨w, fun w₀ => ?_⟩
  let B (n : ℕ) := {z : ℂ | ‖z‖ < 1 ∧ P n ≠ 0 ∧ P n (packet T w₀ w z) = 0}
  have hc : ∀ n, (B n).Countable := by
    intro n
    by_cases hn : P n = 0
    · exact countable_empty.mono fun _ hz => (hz.2.1 hn).elim
    have he := Probe.countable_bad _ (coeff_le T w₀ w) (P n) ⟨n+1, hw n hn⟩
    apply he.mono
    exact fun _ hz => ⟨hz.1, hz.2.2⟩
  apply (countable_iUnion hc).mono
  rintro z ⟨hz, hbad⟩
  unfold detects at hbad
  push Not at hbad
  obtain ⟨n, hn, hzero⟩ := hbad
  exact mem_iUnion.mpr ⟨n, hz, hn, hzero⟩

/-- The finite excitation selects a single word which works as the constant
coefficient for *every* tail. The exceptional set may depend on that tail. -/
theorem anchor_of_gap (T : WightmanTheory H L) (h : T.W1) (hg : PositiveFiniteMassGap T) :
    ∃ w₀ : Word L, ∀ w : ℕ → Word L, {z : ℂ | ‖z‖ < 1 ∧ z ∉ good T w₀ w}.Countable := by
  obtain ⟨b, c, hb, hc, hz, hn⟩ := hg
  let E := T.energyMomentum
  have hp := (finite_cutoff E).mp ⟨c, hc, hn⟩
  obtain ⟨w₀, hw₀⟩ := word_witness T h _ hp
  refine ⟨w₀, fun w => ?_⟩
  have he := Probe.countable_bad _ (coeff_le T w₀ w) (E.projection positive) ⟨0, hw₀⟩
  apply he.mono
  rintro z ⟨hz', hbad⟩
  refine ⟨hz', ?_⟩
  by_contra hzero
  apply hbad
  let v := packet T w₀ w z
  have hm := (proj_iff E v (band_meas b)).mp (DFunLike.congr_fun hz v)
  refine ⟨hz', mt (proj_iff E v positive_meas).mpr hzero,
    b, hb, (E.diagonal v).real positive, ?_⟩
  exact ((eventually_ge_atTop (0 : ℝ)).mono fun t ht =>
    weighted_upper (E.diagonal v) b hm t ht).frequently

/-- No common rate, prefactor, sequence of times or set of parameters is assumed. -/
theorem gap_iff_packets (T : WightmanTheory H L) (h : T.W1) :
    PositiveFiniteMassGap T ↔
      ∃ w₀ : Word L, ∀ w : ℕ → Word L, ¬ (good T w₀ w).Countable := by
  constructor
  · intro hg
    obtain ⟨w₀, hw₀⟩ := anchor_of_gap T h hg
    refine ⟨w₀, fun w hc => ?_⟩
    have hd := ((hw₀ w).union hc).dense_compl ℂ
    obtain ⟨z, hz, hball⟩ :=
      hd.exists_mem_open (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
        ⟨0, Metric.mem_ball_self one_pos⟩
    have hlt : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hball
    exact hz (or_iff_not_imp_right.mpr fun hnot => ⟨hlt, hnot⟩)
  · rintro ⟨w₀, hw₀⟩
    obtain ⟨w, hw⟩ := universal_tail T h
    by_contra hn
    apply hw₀ w
    apply (hw w₀).mono
    rintro z ⟨hz, hp⟩
    exact ⟨hz, fun hv => hn ((gap_iff_detecting_state T _ hv).mpr hp)⟩

/-- The original existence target with just the spectral clause replaced. -/
theorem target_iff_packets :
    (type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main) ↔
      ∀ g : GaugeGroup, g.IsSimple →
        ∃ C : WilsonFamily g, WilsonRegularity C ∧
        ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
          HasTranslationStressTensor T ∧
          ∃ w₀ : Word T.labels, ∀ w : ℕ → Word T.labels, ¬ (good T.theory w₀ w).Countable := by
  constructor
  · intro h g hg
    obtain ⟨C, hc, o, ho, T, ht, hf, hs, hm⟩ := h g hg
    exact ⟨C, hc, o, ho, T, ht, hf, hs,
      (gap_iff_packets T.theory ht.reconstruction.wightman.w1).mp hm⟩
  · intro h g hg
    obtain ⟨C, hc, o, ho, T, ht, hf, hs, hm⟩ := h g hg
    exact ⟨C, hc, o, ho, T, ht, hf, hs,
      (gap_iff_packets T.theory ht.reconstruction.wightman.w1).mpr hm⟩

end Spectral
