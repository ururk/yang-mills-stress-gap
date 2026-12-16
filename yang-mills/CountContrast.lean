import CountMoments

/-! The transfer observable obtained by subtracting two translates
has a mixed cycle measured by four separated Wilson moments. -/
noncomputable section
namespace Count
open Thermal WilsonStrip WilsonCut YangMills YangMills.Wilson MeasureTheory Filter
open scoped WilsonCut

section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem transfer_sub (G : Grid X) (A B : Kernel X) :
    G.transfer μ (A - B) = G.transfer μ A - G.transfer μ B := by
  have hl : G.link (A - B) = G.link A - G.link B := by
    ext i j
    rfl
  rw [Grid.transfer, Grid.transfer, Grid.transfer, hl, mul_sub, sub_mul]

theorem mixed_sub [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [BorelSpace X]
    (K A B M R : Kernel X) (H j : ℕ) :
    loop μ id (mixedWord K (A-B) (M-R) H j) =
      (loop μ id (mixedWord K A M H j) - loop μ id (mixedWord K A R H j)) -
      (loop μ id (mixedWord K B M H j) - loop μ id (mixedWord K B R H j)) := by
  obtain ⟨G,hG⟩ := grids X
  have hl := loop_limit μ (fun k => (G k).approx) (fun k => (G k).approx_measurable) hG
  apply tendsto_nhds_unique (hl (mixedWord K (A-B) (M-R) H j))
  apply (((hl (mixedWord K A M H j)).sub (hl (mixedWord K A R H j))).sub
    ((hl (mixedWord K B M H j)).sub (hl (mixedWord K B R H j)))).congr
  intro k
  simp only [mixed_eq μ (G k), transfer_sub μ, mul_sub, sub_mul, Matrix.trace_sub, Complex.sub_re]
  ring

end

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}

def contrast (C : WilsonFamily g) (hr : WilsonRegularity C) (v : C.Token)
    (N p : ℕ) (b c : Site (C.period p * C.denominator N)) :=
  shifted C hr v N p b - shifted C hr v N p c

def pairDiff (C : WilsonFamily g) (v : C.Token) (N p : ℕ)
    (b c x y : Site (C.period p * C.denominator N)) (j : ℕ) :=
  (spatialMoment C v N p b x j - spatialMoment C v N p b y j) -
  (spatialMoment C v N p c x j - spatialMoment C v N p c y j)

theorem mixed_contrast (L : WilsonData B C) (v : C.Token) :
    ∀ᶠ N in atTop, ∀ p H, (C.period p).val = 2*H → 4 ≤ H →
      ∀ b c x y : Site (C.period p * C.denominator N),
      b timeAxis = 0 → c timeAxis = 0 → x timeAxis = 0 → y timeAxis = 0 →
      ∀ j, 1 ≤ j → j < H →
      loop (law C N p) id (mixedWord (WilsonStrip.empty C N p)
        (contrast C L.regular v N p b c) (contrast C L.regular v N p x y) H j) =
        Z C N p H * pairDiff C v N p b c x y j := by
  let _ := C.probability
  filter_upwards [shifted_mixed L v] with N hN p H hp hH b c x y hb hc hx hy j hj hjH
  have hm := hN p H hp hH
  rw [contrast, contrast, mixed_sub, hm b x hb hx j hj hjH, hm b y hb hy j hj hjH,
    hm c x hc hx j hj hjH, hm c y hc hy j hj hjH]
  simp only [pairDiff, mul_sub]

theorem contrast_pull (hr : WilsonRegularity C) (v : C.Token) (N p : ℕ)
    (b c u : Site (C.period p * C.denominator N)) :
    contrast C hr v N p (b+u) (c+u) =
      pull (shift u) (shift_cont g u) (contrast C hr v N p b c) := by
  have he (a : Site (C.period p * C.denominator N))
      (x : Configuration g (C.period p * C.denominator N)) :
      shift (a+u) x = shift a (shift u x) := by
    funext e
    simp only [shift,add_assoc]
  ext ⟨x,y⟩ : 1
  simp only [contrast, shifted, pull_apply, ContinuousMap.sub_apply, he]

end Count
