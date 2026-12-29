module

public import Sweep.MomentLimit

/-! # Spatial size and traffic parameters after reconnection -/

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


open TestSet
variable {Q J k n t d F : ℕ} {R η κ' : ℝ}
namespace Parameters
variable (p : Parameters)


def gap (e z : ℕ) := AlignedAt.exclusion (p.stepRange z) (p.radiusAt e z + 1)
def repair (e z : ℕ) := p.sizeCut z +
  width (shellRange (p.gap e z) (p.reach z))^3 * p.density z
def stretch (e z : ℕ) := repairedRange (p.gap e z) (p.reach z) (p.radiusAt e z)
def traffic (e z : ℕ) := 2*(routeCost (p.density z) (p.stretch e z))^3

theorem gap_poly (e : ℕ) : Moderate (fun z => (p.gap e z:ℝ)) := by
  have ho := p.outer_poly e
  have ht : Moderate (fun z => (p.stepRange z:ℝ)) := by
    unfold stepRange Book.travelBound Book.travel radius core
    push_cast
    repeat' first | exact Moderate.linear | apply Moderate.const | apply Moderate.power |
      apply Moderate.add | apply Moderate.mul
  unfold gap AlignedAt.exclusion
  push_cast
  repeat' first | assumption | apply Moderate.const | apply Moderate.add | apply Moderate.mul

theorem shell_poly (e : ℕ) :
    Moderate (fun z => (shellRange (p.gap e z) (p.reach z):ℝ)) := by
  have ho := p.gap_poly e
  have hr := p.reach_poly
  unfold shellRange offsetRange reserve
  push_cast
  repeat' first | assumption | apply Moderate.const | apply Moderate.add | apply Moderate.mul

theorem repair_poly (e : ℕ) : Moderate (fun z => (p.repair e z:ℝ)) := by
  have hs := p.size_poly
  have ht := p.shell_poly e
  have hd := p.density_poly
  unfold repair width
  push_cast
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem stretch_poly (e : ℕ) : Moderate (fun z => (p.stretch e z:ℝ)) := by
  have ht := p.shell_poly e
  have ho := p.outer_poly e
  unfold stretch repairedRange
  push_cast
  repeat' first | assumption | apply Moderate.const | apply Moderate.add | apply Moderate.mul

theorem traffic_poly (e : ℕ) : Moderate (fun z => (p.traffic e z:ℝ)) := by
  have hd := p.density_poly
  have hr := p.stretch_poly e
  unfold traffic routeCost width
  push_cast
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem traffic_pos (e z : ℕ) : 1 ≤ p.traffic e z := by
  unfold traffic routeCost width
  change 0 < _
  positivity

variable {Λ : Layout p.H} (hc : Climb Λ p.g u z L)
include hc

theorem gap_eq (e : ℕ) : Book.gateAt Λ p.κ p.N p.M (e*u) = p.gap e z := by
  rw [Book.gateAt,p.radius_eq hc,inRadius,hc.reserve]; rfl

theorem stretch_eq (e : ℕ) : Book.expansion Λ p.κ p.N p.M (e*u) = p.stretch e z := by
  rw [Book.expansion,p.gap_eq hc,p.reach_eq hc,p.radius_eq hc]; rfl

theorem traffic_eq (e : ℕ) :
    Book.gateCost Λ p.κ p.N p.M (e*u) (p.density z) = p.traffic e z := by
  rw [Book.gateCost,p.stretch_eq hc]; rfl

end Parameters

end Mott.Wind.Scale
