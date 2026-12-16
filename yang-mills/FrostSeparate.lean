import FrostTrial
import FrostSlice
import FrostPeel

/-! The spatial trial density is normalized on one section. The
temporal trial preserves the normalization of all section pairs. -/
noncomputable section
namespace Frost
open MeasureTheory Slice Balance
open YangMills (GaugeGroup Axis timeAxis)
open scoped Classical WilsonCut

variable {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  (β : ℝ) (h : ℕ+) (i : Fin 4)

omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem spatial_local (x y : Rect.Configuration g (shape h i))
    (he : ∀ e, Rect.atSlice h.val e → x e = y e) :
    test μ β (spatial h i) x = test μ β (spatial h i) y := by
  unfold test
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨ht,ha,_⟩ := spatial_spec h i p hp
  have hb : p.2.val.2 ≠ timeAxis := by rw [ha]; decide
  have hc : p.2.val.1 ≠ timeAxis := (p.2.property.trans_le (Fin.le_last _)).ne
  have offset (a : Axis) (hne : a ≠ timeAxis) :
      ((p.1 + Pi.single a 1 : Rect.Site (shape h i)) timeAxis).val = h.val := by
    simp [hne.symm,ht]
  have hh : Rect.plaquette x p.1 p.2.val.1 p.2.val.2 =
      Rect.plaquette y p.1 p.2.val.1 p.2.val.2 := by
    rw [Rect.plaquette,Rect.plaquette,he (p.1,_) ⟨ht,hc⟩,
      he (p.1 + Pi.single p.2.val.1 1,_) ⟨offset _ hc,hb⟩,
      he (p.1 + Pi.single p.2.val.2 1,_) ⟨offset _ hb,hc⟩,he (p.1,_) ⟨ht,hb⟩]
  change Real.exp (_ * Mirror.w (Rect.plaquette x _ _ _)) =
    Real.exp (_ * Mirror.w (Rect.plaquette y _ _ _))
  rw [hh]

theorem spatial_norm :
    (∫ U, test μ β (spatial h i) U ∂prior μ h i) = 1 := by
  have hm := peel μ (β/2) 2 (spatial h i) (fun p hp => (spatial_spec h i p hp).2)
    (F:=fun _ => (1:ℝ)) continuous_const (fun _ _ _ _ _ => rfl)
  simp only [mul_one,integral_const,probReal_univ,one_smul] at hm
  unfold test
  rw [integral_div,div_eq_iff (pow_pos (z_pos μ _) _).ne',one_mul]
  exact hm

omit [μ.IsHaarMeasure] in
theorem batch_shift (p : Seam.Face (shape h i)) (hp : p ∈ temporal h i)
    (U V : Rect.Configuration g (shape h i)) (he : ∀ e, e ≠ second p → U e = V e) :
    batch μ β h i U = batch μ β h i V := by
  have ht : (second p).2 = timeAxis := (temporal_spec h i p hp).2.1
  refine Finset.prod_congr rfl fun j _ => ?_
  apply local_eq
  · intro e hx
    apply he
    exact fun h' => hx.2 ((congrArg Prod.snd h').trans ht)
  · intro e hx
    apply he
    exact fun h' => hx.2 ((congrArg Prod.snd h').trans ht)

theorem temporal_norm :
    (∫ U, test μ β (temporal h i) U * batch μ β h i U ∂prior μ h i) = 1 := by
  have hs (p) (hp : p ∈ temporal h i) :
      p.2.val.1 = 2 ∧ (p.1 2).val+1 < (shape h i 2).val :=
    ⟨(temporal_spec h i p hp).1,(temporal_spec h i p hp).2.2⟩
  have hm := peel_second μ (β/2) 2 (temporal h i) hs (batch_cont μ β h i) (batch_shift μ β h i)
  have hn := batch_norm μ β h i
  unfold prior at hn
  rw [hn,mul_one] at hm
  simp_rw [test,div_mul_eq_mul_div,integral_div]
  rw [div_eq_iff (pow_pos (z_pos μ _) _).ne',one_mul]
  exact hm

theorem marginal_discount (hb : 0 ≤ β) :
    (spatial h i).card * (-Real.log (z μ (β/2)) - β/2 * Orbit.density μ (shape h i) β) ≤
      single μ β h i :=
  (test_mean μ β hb _).trans (marginal_test μ β h i (test_cont μ β _)
    (test_pos μ β _) (spatial_norm μ β h i) (spatial_local μ β h i))

theorem temporal_discount (hb : 0 ≤ β) :
    (temporal h i).card * (-Real.log (z μ (β/2)) - β/2 * Orbit.density μ (shape h i) β) +
      ((2*h.val:ℕ):ℝ) * (information μ β h i + 2 * single μ β h i) +
      β * (Orbit.density μ (shape h i) β * Fintype.card (Rect.Site (shape h i))) ≤
        -Real.log (Rect.normalizer μ (shape h i) β) :=
  le_trans (add_le_add (add_le_add (test_mean μ β hb _) le_rfl) le_rfl)
    (trial_test μ β h i (test_cont μ β _) (test_pos μ β _) (temporal_norm μ β h i))

end Frost
