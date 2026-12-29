module

public import Sweep.FourthPins

/-! # Joint room for the comparison shells and the new pin count -/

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


structure Space (e z : ℕ) : Prop where
  shell : 2 * scope (p.repair e z) (p.reach z) ≤ 2^z
  area : width (p.stretch e z+1) ≤ 2^z
  divisor : p.denominator e z ≤ 2^z
  pins : 32 * p.samples e z ≤ 2^z
  cost : p.traffic e z ≤ 2^z
  span : spanFactor (depth z) ≤ 2^z
  edge : 8*p.repair e z+3 ≤ 2^z
  time : (timeCut (p.traffic e z) (depth z))^32 ≤ 2^z
  wave : waveCut (p.traffic e z) z ≤ (2:ℝ)^z

theorem space_eventually (e : ℕ) : ∀ᶠ z in atTop, p.Space e z := by
  have h₁ : Moderate (fun z => (↑(2*scope (p.repair e z) (p.reach z):ℕ):ℝ)) := by
    have := p.repair_poly e
    have hr := p.reach_poly
    unfold scope
    push_cast
    repeat' first | assumption | apply Moderate.const | apply Moderate.add | apply Moderate.mul
  have h₂ : Moderate (fun z => (width (p.stretch e z+1):ℝ)) := by
    have := p.stretch_poly e
    unfold width
    push_cast
    repeat' first | assumption | apply Moderate.const | apply Moderate.add | apply Moderate.mul
  have h₃ : Moderate (fun z => (↑(32*p.samples e z:ℕ):ℝ)) := by
    push_cast
    exact (Moderate.const _).mul (p.samples_poly e)
  have hq := p.traffic_poly e
  have ht : Moderate (fun z => (↑((timeCut (p.traffic e z) (depth z))^32:ℕ):ℝ)) := by
    simp only [Nat.cast_pow]
    exact Moderate.power _ (time_poly hq)
  have hs : Moderate (fun z => (spanFactor (depth z):ℝ)) := by
    unfold spanFactor
    push_cast
    exact (Moderate.const _).mul (depth_poly.add (Moderate.const _))
  have hh : Moderate (fun z => (↑(8*p.repair e z+3:ℕ):ℝ)) := by
    push_cast
    exact ((Moderate.const _).mul (p.repair_poly e)).add (Moderate.const _)
  filter_upwards [mild_nat h₁,mild_nat h₂,mild_nat (p.denominator_poly e),mild_nat h₃,
    mild_nat hq,mild_nat hs,mild_nat hh,mild_nat ht,(wave_poly hq).eventual]
    with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

variable {Λ : Layout p.H} (hc : Climb Λ p.g u z L)
include hc

theorem new_room (hb : Λ.b = p.b) (hs : p.Space e z) :
    roomy Λ (p.κ+1) p.M (week (p.κ+1) p.N p.M * p.cutoffArc e z L) := by
  have hh := hs.divisor.trans (base_small hc)
  have hd : p.divisor z ≤ p.denominator e z := Nat.le_add_right _ _
  have hr := p.room_enough hc hb (hd.trans hh)
  refine lt_of_le_of_lt ?_ hr
  have hm : p.cutoffArc e z L ≤ p.short z L :=
    Nat.div_le_div_left hd (Nat.succ_pos _)
  gcongr

theorem gate_bounds (hb : Λ.b = p.b) (he : 210*p.g ≤ e) (hs : p.fits e z)
    (h : p.Space e z) : Book.GateSizes Λ p.κ p.N p.M (e*u) (p.density z)
      (p.sizeCut z) (p.repair e z) L (p.intensity e z L) := by
  have hf := p.route_bounds hc hb he hs
  have hl := base_small hc
  refine ⟨hf.below,hf.above,hf.room,hf.sites,Nat.le_add_right _ _,?_,?_,?_,?_⟩
  · rw [p.gap_eq hc,p.reach_eq hc]
    exact Nat.le_add_left _ _
  · rw [p.reach_eq hc]
    exact h.shell.trans hl
  · rw [p.stretch_eq hc]
    exact h.area.trans hl
  rw [p.traffic_eq hc,div_mul_eq_mul_div,p.intensity_mul _ _ (lt_of_lt_of_le (by positivity) hl),
    le_div_iff₀ (by norm_num : (0:ℝ) < 4096),mul_comm]
  exact_mod_cast (show 4096 * p.traffic e z ≤ p.samples e z by unfold samples; omega)

end Parameters

end Mott.Wind.Scale
