import BondBase

/-! Swapping a fixed subset of links between two independent replicas
preserves the product Haar measure. The chosen subset can contain an
entire section and avoid the opposite section. -/
noncomputable section
namespace Bond
open MeasureTheory WilsonCut Slice
open YangMills (GaugeGroup timeAxis)
open scoped Classical WilsonCut

def flipAt {E X : Type} (P : E → Prop) (z : Pair E X) : Pair E X :=
  (splice P z.1 z.2, splice P z.2 z.1)

theorem flip_mp {E X : Type} [Fintype E] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (P : E → Prop) :
    MeasurePreserving (flipAt P) (law E μ) (law E μ) := by
  let f (e : E) (x : X × X) := if P e then x.swap else x
  have hf (e : E) : MeasurePreserving (f e) (μ.prod μ) (μ.prod μ) := by
    by_cases he : P e
    · simpa only [f, he, if_true] using (Measure.measurePreserving_swap (μ:=μ) (ν:=μ))
    · simp only [f, he, if_false]
      exact MeasurePreserving.id (μ.prod μ)
  have h := measurePreserving_arrowProdEquivProdArrow X X E (fun _ => μ) (fun _ => μ)
  convert h.comp ((measurePreserving_pi _ _ hf).comp h.symm) using 1
  funext z
  apply Prod.ext
  · funext e
    change splice P z.1 z.2 e = (f e (z.1 e,z.2 e)).1
    by_cases he : P e <;> simp [splice, f, he]
  · funext e
    change splice P z.2 z.1 e = (f e (z.1 e,z.2 e)).2
    by_cases he : P e <;> simp [splice, f, he]

variable {g : GaugeGroup} {l : Rect.Size}

abbrev Twins (g : GaugeGroup) (l : Rect.Size) := Pair (Rect.Edge l) g.image

theorem far_time (h : ℕ+) (hl : (l timeAxis).val = 2*2*h.val)
    {e : Rect.Edge l} (he : Rect.atSlice h.val e) :
    level (3*h.val) (e.1 + Rect.center l h.val (1 : Fin 2), e.2) := by
  have ha : e.1 timeAxis = (h.val : ZMod (l timeAxis).val) := by
    rw [← he.1, ZMod.natCast_zmod_val]
  change ((e.1 + Rect.center l h.val (1 : Fin 2)) timeAxis).val = _
  simp only [Pi.add_apply, ha, Rect.center, Pi.single_eq_same, Fin.val_one, mul_one]
  rw [← Nat.cast_add, show h.val + 2*h.val = 3*h.val by omega]
  exact ZMod.val_natCast_of_lt (show 3*h.val < (l timeAxis).val by
    rw [hl]
    exact Nat.mul_lt_mul_of_pos_right (by decide) h.property)

def direct (h : ℕ+) (f : Rect.Configuration g l → Rect.Configuration g l → ℝ)
    (z : Twins g l) := f (Rect.view h.val (1:Fin 2) z.1) (Rect.view h.val (0:Fin 2) z.1)

def crossed (h : ℕ+) (f : Rect.Configuration g l → Rect.Configuration g l → ℝ)
    (z : Twins g l) := f (Rect.view h.val (1:Fin 2) z.2) (Rect.view h.val (0:Fin 2) z.1)

def Local (h : ℕ+) (f : Rect.Configuration g l → Rect.Configuration g l → ℝ) : Prop :=
  ∀ x x' y y', (∀ e, Rect.atSlice h.val e → x e = x' e) →
    (∀ e, Rect.atSlice h.val e → y e = y' e) → f x y = f x' y'

theorem sections (h : ℕ+) (hl : (l timeAxis).val = 2*2*h.val)
    {f : Rect.Configuration g l → Rect.Configuration g l → ℝ} (hf : Local h f)
    (P : Rect.Edge l → Prop) (ha : ∀ e, level (3*h.val) e → P e)
    (hb : ∀ e, level h.val e → ¬ P e) (z : Twins g l) :
    direct h f (flipAt P z) = crossed h f z := by
  apply hf
  · intro e he
    exact if_pos (ha _ (far_time h hl he))
  · intro e he
    have hz : Rect.center l h.val (0:Fin 2) = 0 := by simp [Rect.center]
    simp only [Rect.view, hz, add_zero, flipAt, splice]
    exact if_neg (hb e he.1)

end Bond
