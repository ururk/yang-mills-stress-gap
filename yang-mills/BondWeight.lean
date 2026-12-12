import BondExpansion
import BondDensity
import MirrorFace

/-! Expand the actual two-copy Wilson weight over active plaquettes.
Invariance of a term needs a common choice on each active plaquette only. -/
noncomputable section
namespace Bond
open Real WilsonCut
open YangMills (GaugeGroup)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

def factor (β : ℝ) (z : Twins g l) (p : Face l) :=
  exp (-β * (Seam.observable p z.1 + Seam.observable p z.2))

def base (β : ℝ) := exp (-4 * β)

theorem factor_range {β : ℝ} (hb : 0 ≤ β) (z : Twins g l) (p : Face l) :
    base β ≤ factor β z p ∧ factor β z p ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (Mirror.face_range p z.1)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (Mirror.face_range p z.2)
  unfold base factor
  rw [exp_le_exp, exp_le_one_iff]
  constructor
  · nlinarith only [hb,h₂,h₄]
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (by linarith only [h₁,h₃])

theorem factors (β : ℝ) (z : Twins g l) : (∏ p, factor β z p) = density β z := by
  unfold factor density
  rw [← exp_sum, ← exp_add, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  rfl

def term (β : ℝ) (s : Finset (Face l)) (z : Twins g l) := piece (factor β z) (base β) s

theorem term_sum (β : ℝ) (z : Twins g l) :
    (∑ s : Finset (Face l), term β s z) = density β z :=
  (sum_piece _ _).trans (factors β z)

theorem term_nonneg {β : ℝ} (hb : 0 ≤ β) (s : Finset (Face l)) (z : Twins g l) :
    0 ≤ term β s z :=
  piece_nonneg (exp_pos _).le (factor_range hb z) s

theorem term_cont (β : ℝ) (s : Finset (Face l)) :
    Continuous (term (g:=g) β s) := by
  unfold term piece
  refine continuous_finsetProd _ fun p _ => ?_
  by_cases hp : p ∈ s
  · simp only [if_pos hp]
    have ho := Seam.observable_cont g p
    exact (continuous_const.mul
      ((ho.comp continuous_fst).add (ho.comp continuous_snd))).rexp.sub continuous_const
  · simp only [if_neg hp]
    exact continuous_const

private theorem face_eq (p : Face l) {U V : Rect.Configuration g l}
    (he : ∀ e ∈ support p, U e = V e) : Seam.observable p U = Seam.observable p V := by
  have a := he (p.1,p.2.val.1) (by simp [support])
  have b := he (p.1 + Pi.single p.2.val.1 1,p.2.val.2) (by simp [support])
  have c := he (p.1 + Pi.single p.2.val.2 1,p.2.val.1) (by simp [support])
  have d := he (p.1,p.2.val.2) (by simp [support])
  simp only [Seam.observable, Rect.face, Rect.plaquette, a,b,c,d]

theorem term_flip (β : ℝ) {s : Finset (Face l)} {P : Rect.Edge l → Prop}
    (hp : ∀ p ∈ s, (∀ e ∈ support p, P e) ∨ (∀ e ∈ support p, ¬ P e)) (z : Twins g l) :
    term β s (flipAt P z) = term β s z := by
  unfold term piece
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hs : p ∈ s
  · simp only [if_pos hs, factor, flipAt]
    rcases hp p hs with ha|ha
    · rw [face_eq p (U:=splice P z.1 z.2) (V:=z.2) (fun e he => if_pos (ha e he)),
        face_eq p (U:=splice P z.2 z.1) (V:=z.1) (fun e he => if_pos (ha e he)), add_comm]
    · rw [face_eq p (U:=splice P z.1 z.2) (V:=z.1) (fun e he => if_neg (ha e he)),
        face_eq p (U:=splice P z.2 z.1) (V:=z.2) (fun e he => if_neg (ha e he))]
  · simp only [if_neg hs]

end Bond
