import ChessProbe

/-! Independent Haar averages on vertex-disjoint mixed plaquettes.
The one-vertex gauge insertion follows BondMixed in each coordinate
plane. Swapping replicas handles the opposite orientation. -/
noncomputable section
namespace Chess
open YangMills (GaugeGroup Axis)
open Bond (Twins flipAt prior₂ density density_cont density_integral)
open MeasureTheory
open scoped WilsonCut Classical Matrix.Norms.Frobenius

variable {g : GaugeGroup} {l : Rect.Size}

private theorem site_corners (a : Axis) (ha : 0 < a) (hl : ∀ a, 2 ≤ (l a).val) (x : Rect.Site l) :
    let e0 : Rect.Site l := Pi.single (0:Axis) 1
    let et : Rect.Site l := Pi.single a 1
    x ≠ x + e0 ∧ x ≠ x + et ∧ x ≠ x + e0 + et ∧
      x + et ≠ x + e0 ∧ x + et ≠ x + e0 + et := by
  have hne (a : Axis) : x a ≠ x a + 1 := by
    intro he
    have hz := add_left_cancel (he.symm.trans (add_zero _).symm)
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (hl a), ZMod.val_zero] at hv
    contradiction
  have ht : (0:Axis) ≠ a := ha.ne
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro he
    exact hne 0 (by simpa using congrFun he 0)
  · intro he
    exact hne a (by simpa using congrFun he a)
  · intro he
    exact hne 0 (by simpa [ht] using congrFun he 0)
  · intro he
    exact hne 0 (by simpa [ht] using congrFun he 0)
  · intro he
    exact hne 0 (by simpa [ht] using congrFun he 0)

private def twist (p : Rect.Site l) (v : g.image) (y : Rect.Site l) :=
  if p = y then v⁻¹ else 1

private def rotate (p : Rect.Site l) (v : g.image) (z : Twins g l) : Twins g l :=
  (z.1,Orbit.act (twist p v) z.2)

private theorem turn (a b c d v : g.image) :
    Mirror.w (a * (b * ((v⁻¹*c)⁻¹ * d⁻¹))) =
      Mirror.w ((d⁻¹ * (a * (b * c⁻¹))) * v) := by
  calc
    _ = Mirror.w (((a * (b * c⁻¹)) * v) * d⁻¹) := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    _ = _ := by
      rw [Mirror.w_swap]
      simp only [mul_assoc]

private theorem insert_one (g : GaugeGroup) (a : Axis) (hpos : 0 < a) (hl : ∀ a, 2 ≤ (l a).val)
    (P : Rect.Edge l → Prop) (x : Rect.Site l) (ha : ¬ P (x,0))
    (hc : P (x + Pi.single a 1,0)) :
    ∃ p ∈ vertices x a, ∀ z : Twins g l, ∃ u : g.image, ∀ v : g.image,
      Seam.observable (x,dir a hpos) (flipAt P (rotate p v z)).1 = Mirror.w (u*v) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := site_corners a hpos hl x
  have ht : x + Pi.single a 1 + Pi.single (0:Axis) 1 =
      x + Pi.single (0:Axis) 1 + Pi.single a 1 := add_right_comm _ _ _
  by_cases hd : P (x,a)
  · refine ⟨x, by simp [vertices], fun z => ⟨Rect.plaquette (flipAt P z).1 x 0 a, fun v => ?_⟩⟩
    change Mirror.w (Rect.plaquette (flipAt P (rotate x v z)).1 x 0 a) = _
    simp only [Rect.plaquette, flipAt, WilsonCut.splice, ha, hc, hd, rotate, Orbit.act,
      Orbit.tip, ht, twist, h₁, h₂, h₃, if_true, if_false, inv_one, one_mul, mul_one,
      mul_inv_rev, inv_inv, mul_assoc]
  let y := x + Pi.single a 1
  refine ⟨y, by simp [vertices,y], fun z => ?_⟩
  let U := (flipAt P z).1
  refine ⟨(U (x,a))⁻¹ * (U (x,0) *
    (U (x + Pi.single (0:Axis) 1,a) * (U (y,0))⁻¹)), fun v => ?_⟩
  change Mirror.w (Rect.plaquette (flipAt P (rotate y v z)).1 x 0 a) = _
  rw [← turn]
  simp only [Rect.plaquette, U, y, flipAt, WilsonCut.splice, ha, hc, hd, rotate, Orbit.act,
    Orbit.tip, ht, twist, h₄, h₅, if_true, if_false, inv_one, one_mul, mul_one]

private def gauge (b : Bool) (p : Rect.Site l) (v : g.image) (z : Twins g l) : Twins g l :=
  if b then (rotate p v z.swap).swap else rotate p v z

private theorem insert_gauge (g : GaugeGroup) (a : Axis) (ha : 0 < a) (hl : ∀ i, 2 ≤ (l i).val)
    (P : Rect.Edge l → Prop) (x : Rect.Site l)
    (opp : P (x,0) ↔ ¬ P (x + Pi.single a 1,0)) :
    ∃ b : Bool, ∃ p ∈ vertices x a, ∀ z : Twins g l, ∃ u : g.image, ∀ v : g.image,
      Seam.observable (x,dir a ha) (flipAt P (gauge b p v z)).1 = Mirror.w (u*v) := by
  by_cases hx : P (x,0)
  · let Q := fun e => ¬ P e
    obtain ⟨p,hp,hh⟩ := insert_one g a ha hl Q x (not_not.mpr hx) (opp.mp hx)
    have he (w : Twins g l) : (flipAt P w.swap).1 = (flipAt Q w).1 := by
      funext e
      by_cases h : P e <;> simp [flipAt, WilsonCut.splice, Q, h]
    refine ⟨true,p,hp,fun z => ?_⟩
    obtain ⟨u,hu⟩ := hh z.swap
    exact ⟨u,fun v => by simp only [gauge, if_true, he, hu]⟩
  obtain ⟨p,hp,hh⟩ := insert_one g a ha hl P x hx (by_contra fun he => hx (opp.mpr he))
  exact ⟨false,p,hp,hh⟩

private theorem gauge_outside (a : Axis) (ha : 0 < a) (x : Rect.Site l) (P : Rect.Edge l → Prop)
    (b : Bool) {p : Rect.Site l} (hp : p ∉ vertices x a) (v : g.image) (z : Twins g l) (k : ℝ) :
    mixed k a ha x P (gauge b p v z) = mixed k a ha x P z := by
  have ht : x + Pi.single a 1 + Pi.single (0:Axis) 1 =
      x + Pi.single (0:Axis) 1 + Pi.single a 1 := add_right_comm _ _ _
  simp only [vertices, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hp
  change Real.exp (1 - k * Mirror.w (Rect.plaquette (flipAt P (gauge b p v z)).1 x 0 a)) =
    Real.exp (1 - k * Mirror.w (Rect.plaquette (flipAt P z).1 x 0 a))
  cases b <;> simp [gauge, rotate, Rect.plaquette, flipAt, WilsonCut.splice,
    Orbit.act, Orbit.tip, ht, twist, h₀, h₁, h₂, h₃]

private theorem rotate_cont (p : Rect.Site l) :
    Continuous (fun w : g.image × Twins g l => rotate p w.1 w.2) := by
  have hc (y : Rect.Site l) : Continuous (fun w : g.image × Twins g l => twist p w.1 y) := by
    by_cases he : p = y
    · simp only [twist, if_pos he]
      exact continuous_fst.inv
    simp only [twist, if_neg he]
    exact continuous_const
  refine (continuous_snd.fst).prodMk (continuous_pi fun e => ?_)
  exact ((hc e.1).mul ((continuous_apply e).comp continuous_snd.snd)).mul
    (hc (Orbit.tip e)).inv

private theorem gauge_cont (b : Bool) (p : Rect.Site l) :
    Continuous (fun w : g.image × Twins g l => gauge b p w.1 w.2) := by
  cases b
  · exact rotate_cont p
  · exact continuous_swap.comp ((rotate_cont p).comp
      (continuous_fst.prodMk (continuous_swap.comp continuous_snd)))

private theorem gauge_density (b : Bool) (p : Rect.Site l) (β : ℝ) (v : g.image) (z : Twins g l) :
    density β (gauge b p v z) = density β z := by
  cases b <;> simp [gauge, rotate, density, Orbit.energy]

variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

private theorem gauge_mp (b : Bool) (p : Rect.Site l) (v : g.image) :
    MeasurePreserving (gauge b p v) (prior₂ g l μ) (prior₂ g l μ) := by
  cases b
  · exact (MeasurePreserving.id (Rect.prior g l μ)).prod (Orbit.act_mp μ (twist p v))
  · exact (Orbit.act_mp μ (twist p v)).prod (MeasurePreserving.id (Rect.prior g l μ))

private theorem step (β k : ℝ) (hl : ∀ i, 2 ≤ (l i).val) (a : Axis) (ha : 0 < a)
    (x : Rect.Site l) (P : Rect.Edge l → Prop) (opp : P (x,0) ↔ ¬ P (x + Pi.single a 1,0))
    (F : Twins g l → ℝ) (hF : Continuous F)
    (hi : ∀ b p, p ∈ vertices x a → ∀ v z, F (gauge b p v z) = F z) :
    (∫ z, density β z * F z * mixed k a ha x P z ∂(prior₂ g l μ)) =
      (∫ z, density β z * F z ∂(prior₂ g l μ)) *
      ∫ v, Real.exp (1 - k * Mirror.w v) ∂μ := by
  obtain ⟨b,p,hp,hh⟩ := insert_gauge g a ha hl P x opp
  let ν := prior₂ g l μ
  let f (z : Twins g l) := density β z * F z * mixed k a ha x P z
  have hf : Continuous f :=
    ((density_cont g l β).mul hF).mul (mixed_cont k a ha x P)
  have ht (v : g.image) : (∫ z, f (gauge b p v z) ∂ν) = ∫ z, f z ∂ν := by
    have hm := gauge_mp μ b p v
    have he := integral_map (μ:=ν) hm.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hm.map_eq] at he
    exact he.symm
  have hs (z : Twins g l) :
      (∫ v, f (gauge b p v z) ∂μ) =
        density β z * F z * ∫ v, Real.exp (1 - k * Mirror.w v) ∂μ := by
    obtain ⟨u,he⟩ := hh z
    simp only [f,gauge_density,hi b p hp,mixed,he]
    rw [integral_const_mul]
    exact congrArg (density β z * F z * ·)
      (integral_mul_left_eq_self (fun v => Real.exp (1 - k * Mirror.w v)) u)
  have hint : Integrable (fun w : g.image × Twins g l => f (gauge b p w.1 w.2)) (μ.prod ν) :=
    (hf.comp (gauge_cont b p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ v, ∫ z, f (gauge b p v z) ∂ν ∂μ := by
      simp only [ht,integral_const,probReal_univ,one_smul]
      rfl
    _ = ∫ z, ∫ v, f (gauge b p v z) ∂μ ∂ν :=
      integral_integral_swap (f:=fun v z => f (gauge b p v z)) hint
    _ = _ := by
      simp only [hs]
      rw [integral_mul_const]

theorem mixed_integral (β k : ℝ) (hl : ∀ i, 2 ≤ (l i).val) (a : Axis) (ha : 0 < a)
    (S : Finset (Rect.Site l)) (P : Rect.Site l → Rect.Edge l → Prop)
    (opp : ∀ x ∈ S, P x (x,0) ↔ ¬ P x (x + Pi.single a 1,0))
    (disj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (vertices x a) (vertices y a)) :
    (∫ z, density β z * ∏ x ∈ S, mixed k a ha x (P x) z ∂(prior₂ g l μ)) =
      (Rect.normalizer μ l β)^2 * (∫ v, Real.exp (1 - k * Mirror.w v) ∂μ)^S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, mul_one, Finset.card_empty, pow_zero]
    exact density_integral μ β l
  | @insert x S hx ih =>
    have hS := Finset.subset_insert x S
    have he := ih (fun y hy => opp y (hS hy))
      (fun y hy w hw => disj y (hS hy) w (hS hw))
    let F := fun z : Twins g l => ∏ y ∈ S, mixed k a ha y (P y) z
    have hF : Continuous F := continuous_finsetProd _ fun y _ => mixed_cont k a ha y (P y)
    have hi (b p) (hp : p ∈ vertices x a) (v z) : F (gauge b p v z) = F z := by
      apply Finset.prod_congr rfl
      intro y hy
      have hxy : x ≠ y := by rintro rfl; contradiction
      have h := disj x (Finset.mem_insert_self _ _) y (hS hy) hxy
      exact gauge_outside a ha y (P y) b (Finset.disjoint_left.mp h hp) v z k
    rw [Finset.card_insert_of_notMem hx, pow_succ _ S.card, ← mul_assoc, ← he]
    refine Eq.trans ?_ (step μ β k hl a ha x (P x) (opp x (Finset.mem_insert_self _ _)) F hF hi)
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [F]
    rw [Finset.prod_insert hx, mul_comm (mixed k a ha x (P x) z), mul_assoc]

end Chess
