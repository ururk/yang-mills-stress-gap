import ThermalAction
import ThermalStrip
import CutHaar

/-! Half of a two-unit Wilson strip. Spatial links at 0 and d are read
from their respective boundary configurations. All other active links
come from one independent sample of the product Haar law. -/
noncomputable section
namespace WilsonStrip
open WilsonCut YangMills YangMills.Wilson Thermal
open scoped Classical
variable {g : GaugeGroup} {l : ℕ+}

def atSlice (d : ℕ) (e : Site l × Axis) : Prop :=
  (e.1 timeAxis).val = d ∧ e.2 ≠ timeAxis

def part (d : ℕ) (t x a : Configuration g l) : Configuration g l :=
  fun e => if atSlice 0 e then t e else if atSlice d e then x e else a e

theorem part_cont (g : GaugeGroup) (l : ℕ+) (d : ℕ) :
    Continuous (fun z : Configuration g l × Configuration g l × Configuration g l =>
      part d z.1 z.2.1 z.2.2) := by
  apply continuous_pi
  intro e
  simp only [part]
  split_ifs <;> fun_prop

def boltz (g : GaugeGroup) (l : ℕ+) (d : ℕ) (β : ℝ) : Triple (Configuration g l) :=
  ⟨fun z => (Real.exp (-β * energy d (part d z.1 z.2.1 z.2.2)) : ℂ),
    Complex.continuous_ofReal.comp (continuous_const.mul
      ((energy_continuous g l d).comp (part_cont g l d))).rexp⟩

theorem boltz_star (d : ℕ) (β : ℝ) (z : Configuration g l × Configuration g l × Configuration g l) :
    star (boltz g l d β z) = boltz g l d β z :=
  Complex.conj_ofReal _

end WilsonStrip
