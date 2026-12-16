import CountChecks
import CountPowers

/-! The two measured requirements at logarithmic time.
The squared cross differences are averaged over ordered pairs. -/
noncomputable section
namespace Count
open Filter
open scoped Topology

variable {I : Type} [Fintype I] {H : ℕ} {α b c : ℝ}

def Polynomial (H : ℕ) (α b c : ℝ) (z : ℕ → ℝ) (P : I → I → ℕ → ℝ) : Prop :=
  (∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ c * Real.log H ∧ (z t)^2 < (H:ℝ)^α * z (2*t)) ∧
    mass (signal P) ≤ (H:ℝ)^(-b) * (size I * z H)^2

theorem schedules (ha : 0 ≤ α) (hb : 2*α < b) (hc : 0 < c) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ H : ℕ in atTop, 0 < err H ∧ ∀ (J : Type) [Fintype J] [Nonempty J]
        (z : ℕ → ℝ) (P : J → J → ℕ → ℝ), 0 < z H → Polynomial H α b c z P →
          ∃ t : ℕ, Checks H t q (err H) ((H:ℝ)^α) z P := by
  obtain ⟨q,hq,hq',err,he,h⟩ := powers ha hb hc
  refine ⟨q,hq,hq',err,he,?_⟩
  filter_upwards [h] with H hH
  refine ⟨hH.1,?_⟩
  intro J _ _ z P hz hp
  obtain ⟨⟨t,ht,hl,hu⟩,hv⟩ := hp
  obtain ⟨h₁,h₂,h₃⟩ := hH.2 t hl
  refine ⟨t,ht,h₁,hz,hu,h₂,?_⟩
  have hr : 0 < size J := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ 8*((H:ℝ)^α)^2 * ((H:ℝ)^(-b) * (size J * z H)^2) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = 8*((H:ℝ)^α)^2 * (H:ℝ)^(-b) * (size J * z H)^2 := by ring
    _ < (err H * q^(4*t))^2 * (size J * z H)^2 :=
      mul_lt_mul_of_pos_right h₃ (by positivity)
    _ = _ := by ring

end Count
