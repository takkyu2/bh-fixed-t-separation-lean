module

public import Sweep.ScaleClock

/-! # Polynomial bounds for the cut size, dilation and probe intensity -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Scale
set_option synthInstance.maxSize 512


open Atlas Atlas.Stack Mott.Patch Wind.Resolvent Sweep.Chain
open Schedule (Moderate)
variable {e z u g H L m N M κ : ℕ} {ℓ : Layout H}
set_option exponentiation.threshold 4096

namespace Parameters
variable (p : Parameters)

theorem density_poly : Moderate (fun z => (p.density z:ℝ)) := by
  unfold density threshold depth
  push_cast
  repeat' first | exact Moderate.linear | apply Moderate.const | apply Moderate.power |
    apply Moderate.mul

theorem reach_poly : Moderate (fun z => (p.reach z:ℝ)) := by
  unfold reach stepRange Book.travelBound Book.travel radius core
  push_cast
  repeat' first | exact Moderate.linear | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem size_poly : Moderate (fun z => (p.sizeCut z:ℝ)) := by
  have hd := p.density_poly
  have hr := p.reach_poly
  unfold sizeCut width
  push_cast
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem room_poly : Moderate (fun z => (p.room z:ℝ)) := by
  have hs := p.size_poly
  have hr := p.reach_poly
  unfold room scope core
  push_cast
  repeat' first | assumption | exact Moderate.linear | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem outer_poly (e : ℕ) : Moderate (fun z => (p.radiusAt e z:ℝ)) := by
  unfold radiusAt stepRange Book.travelBound Book.travel radius core
  push_cast
  repeat' first | exact Moderate.linear | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem comparison_poly (e : ℕ) : Moderate (fun z => (p.comparison e z:ℝ)) := by
  have hd := p.density_poly
  have hr := p.outer_poly e
  unfold comparison routeCost width
  push_cast
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem divisor_poly : Moderate (fun z => (p.divisor z:ℝ)) := by
  unfold divisor blockCost cover core
  push_cast
  repeat' first | exact Moderate.linear | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem probes_poly : Moderate (fun z => (p.probes z:ℝ)) := by
  have hd := p.divisor_poly
  have hr := p.reach_poly
  unfold probes width threshold depth
  push_cast
  repeat' first | assumption | exact Moderate.linear | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem choose_outer :
    ∃ e, 210*p.g ≤ e ∧ ∀ᶠ z : ℕ in atTop, p.room z ≤ z^e := by
  obtain ⟨i,hi⟩ := p.room_poly
  refine ⟨i+210*p.g,Nat.le_add_left _ _,?_⟩
  filter_upwards [hi,eventually_ge_atTop 1] with z hz h
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at hz
  exact le_trans (by exact_mod_cast hz : p.room z ≤ z^i)
    (Nat.pow_le_pow_right h (Nat.le_add_right _ _))

end Parameters

end Mott.Wind.Scale
