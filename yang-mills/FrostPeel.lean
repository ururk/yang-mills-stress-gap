import FrostLeaf

/-! Integrating spatial links in order of increasing layer removes
the open plaquettes one by one. The transverse edge may be the first
or the second direction of the face. -/
noncomputable section
namespace Frost
open Finset MeasureTheory
open Seam (Face observable)
open YangMills (GaugeGroup Axis)
open scoped Classical WilsonCut

variable {g : GaugeGroup} {l : Rect.Size}

private theorem later_site {a : Axis} {x y : Rect.Site l}
    (hy : (y a).val + 1 < (l a).val) (hle : (x a).val ≤ (y a).val) :
    y + Pi.single a 1 ≠ x := by
  have ho : (1 : ZMod (l a).val).val = 1 := ZMod.val_one'' (by omega)
  intro he
  have hc := congrArg ZMod.val (congrFun he a)
  rw [Pi.add_apply,Pi.single_eq_same,ZMod.val_add_of_lt (by omega),ho] at hc
  omega

variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (β : ℝ)

private theorem ordered (a : Axis) (b : Face l → Axis) (S : Finset (Face l))
    (hs : ∀ p ∈ S, b p ≠ a ∧ (p.1 a).val + 1 < (l a).val ∧
      ∀ U : Rect.Configuration g l, observable p U = Mirror.w (Rect.plaquette U p.1 (b p) a))
    (hj : ∀ p ∈ S, ∀ q ∈ S, q ≠ p → (q.1,b q) ≠ (p.1,b p))
    {F : Rect.Configuration g l → ℝ} (hc : Continuous F)
    (hi : ∀ p ∈ S, ∀ U V, (∀ e, e ≠ (p.1,b p) → U e = V e) → F U = F V) :
    (∫ U, (∏ p ∈ S, Real.exp (-β * observable p U)) * F U ∂(Rect.prior g l μ)) =
      z μ β ^ S.card * ∫ U, F U ∂(Rect.prior g l μ) := by
  induction S using Finset.strongInductionOn with | _ S ih
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨p,hp,hmin⟩ := exists_min_image S (fun p => (p.1 a).val) hne
  let T := S.erase p
  have ht : T ⊆ S := erase_subset _ _
  have hrec := ih T (erase_ssubset hp)
    (fun q hq => hs q (ht hq))
    (fun q hq r hr => hj q (ht hq) r (ht hr)) (fun q hq => hi q (ht hq))
  let G (U : Rect.Configuration g l) := (∏ q ∈ T, Real.exp (-β * observable q U)) * F U
  have hg : Continuous G := (continuous_finsetProd _ fun q _ =>
    (continuous_const.mul (Seam.observable_cont g q)).rexp).mul hc
  obtain ⟨hb,hx,hobs⟩ := hs p hp
  have independent (U V : Rect.Configuration g l)
      (h : ∀ e, e ≠ (p.1,b p) → U e = V e) : G U = G V := by
    unfold G
    rw [hi p hp U V h]
    apply congrArg (· * F V)
    refine prod_congr rfl fun q hq => ?_
    obtain ⟨hne',hq'⟩ := mem_erase.mp hq
    obtain ⟨_,hy,he⟩ := hs q hq'
    have hy' : q.1 + Pi.single a 1 ≠ p.1 := later_site hy (hmin q hq')
    have h₁ := h _ (hj p hp q hq' hne')
    have h₂ := h (q.1 + Pi.single (b q) 1,a) (fun h' => hb (Prod.mk.inj h').2.symm)
    have h₃ := h (q.1 + Pi.single a 1,b q) (fun h' => hy' (Prod.mk.inj h').1)
    have h₄ := h (q.1,a) (fun h' => hb (Prod.mk.inj h').2.symm)
    rw [he,he,Rect.plaquette,Rect.plaquette,h₁,h₂,h₃,h₄]
  have he (U : Rect.Configuration g l) :
      (∏ q ∈ S, Real.exp (-β * observable q U)) * F U =
        Real.exp (-β * Mirror.w (Rect.plaquette U p.1 (b p) a)) * G U := by
    rw [← Finset.mul_prod_erase _ _ hp,hobs,mul_assoc]
  simp_rw [he]
  rw [leaf μ β p.1 (b p) a hb (later_site hx le_rfl) hg independent]
  change z μ β * (∫ U, (∏ q ∈ T, Real.exp (-β * observable q U)) * F U ∂(Rect.prior g l μ)) = _
  rw [hrec,← mul_assoc,← pow_succ',show T.card + 1 = S.card from card_erase_add_one hp]

theorem peel (a : Axis) (S : Finset (Face l)) (hs : ∀ p ∈ S, openAt a p)
    {F : Rect.Configuration g l → ℝ} (hc : Continuous F)
    (hi : ∀ p ∈ S, ∀ U V, (∀ e, e ≠ first p → U e = V e) → F U = F V) :
    (∫ U, (∏ p ∈ S, Real.exp (-β * observable p U)) * F U ∂(Rect.prior g l μ)) =
      z μ β ^ S.card * ∫ U, F U ∂(Rect.prior g l μ) := by
  refine ordered μ β a (fun p => p.2.val.1) S ?_
    (fun _ hp _ hq => distinct (hs _ hp) (hs _ hq)) hc hi
  intro p hp
  obtain ⟨ha,hx⟩ := hs p hp
  subst a
  exact ⟨p.2.property.ne,hx,fun _ => rfl⟩

def second (p : Face l) : Rect.Edge l := (p.1,p.2.val.2)

theorem peel_second (a : Axis) (S : Finset (Face l))
    (hs : ∀ p ∈ S, p.2.val.1 = a ∧ (p.1 a).val + 1 < (l a).val)
    {F : Rect.Configuration g l → ℝ} (hc : Continuous F)
    (hi : ∀ p ∈ S, ∀ U V, (∀ e, e ≠ second p → U e = V e) → F U = F V) :
    (∫ U, (∏ p ∈ S, Real.exp (-β * observable p U)) * F U ∂(Rect.prior g l μ)) =
      z μ β ^ S.card * ∫ U, F U ∂(Rect.prior g l μ) := by
  refine ordered μ β a (fun p => p.2.val.2) S ?_ ?_ hc hi
  · intro p hp
    obtain ⟨ha,hx⟩ := hs p hp
    subst a
    refine ⟨p.2.property.ne.symm,hx,fun U => ?_⟩
    change Mirror.w (Rect.plaquette U p.1 p.2.val.1 p.2.val.2) = _
    rw [← Mirror.w_inv]
    congr 1
    unfold Rect.plaquette
    group
  intro p hp q hq hne he
  obtain ⟨hx,hd⟩ := Prod.mk.inj he
  exact hne (Prod.ext hx (Subtype.ext (Prod.ext ((hs q hq).1.trans (hs p hp).1.symm) hd)))

end Frost
