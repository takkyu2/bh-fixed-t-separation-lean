module

public import Sweep.ScaleBox

/-! # Fitting every comparison neighbourhood in the translated box -/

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

def fits (e z : ℕ) :=
  6*p.b*p.H*z^e ≤ 2^z ∧ p.room z ≤ z^e ∧
  2*scope (p.sizeCut z) (p.reach z) ≤ 2^z ∧ width (p.radiusAt e z+1) ≤ 2^z ∧
  p.divisor z ≤ 2^z ∧ 2*p.probes z ≤ 2^z ∧ p.density z ≤ 2^z

theorem eventually_fits : ∃ e, 210*p.g ≤ e ∧ ∀ᶠ z in atTop, p.fits e z := by
  obtain ⟨e,he,hr⟩ := p.choose_outer
  have h₁ : Moderate (fun z : ℕ => (↑(6*p.b*p.H*z^e:ℕ):ℝ)) := by
    push_cast
    exact (Moderate.const _).mul (Moderate.power _ Moderate.linear)
  have h₂ : Moderate (fun z => (↑(2*scope (p.sizeCut z) (p.reach z):ℕ):ℝ)) := by
    have := p.size_poly
    have hr := p.reach_poly
    unfold scope
    push_cast
    repeat' first | assumption | apply Moderate.const | apply Moderate.add | apply Moderate.mul
  have h₃ : Moderate (fun z => (width (p.radiusAt e z+1):ℝ)) := by
    have := p.outer_poly e
    unfold width
    push_cast
    repeat' first | assumption | apply Moderate.const | apply Moderate.add | apply Moderate.mul
  have h₄ : Moderate (fun z => (↑(2*p.probes z:ℕ):ℝ)) := by
    push_cast
    exact (Moderate.const _).mul p.probes_poly
  exact ⟨e,he,(mild_nat h₁).and (hr.and ((mild_nat h₂).and ((mild_nat h₃).and
    ((mild_nat p.divisor_poly).and ((mild_nat h₄).and (mild_nat p.density_poly))))))⟩


variable {Λ : Layout p.H} (hc : Climb Λ p.g u z L)
include hc

theorem route_bounds (hb : Λ.b = p.b) (he : 210*p.g ≤ e) (hs : p.fits e z) :
    Book.RouteSizes Λ p.κ p.N p.M (e*u) (p.density z) (p.sizeCut z) L (p.densityRate z L) := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hs
  have hl := base_small hc
  refine ⟨?_,p.above hc hb (h₁.trans hl),?_,?_,?_,?_,?_⟩
  · rw [hc.depth]
    exact Nat.mul_le_mul_right _ he
  · rw [p.reach_eq hc,hc.reserve,hc.power]
    exact h₂
  · rw [p.reach_eq hc]; exact le_rfl
  · rw [p.reach_eq hc]; exact h₃.trans hl
  · rw [p.radius_eq hc]; exact h₄.trans hl
  rw [p.reach_eq hc,p.density_mul _ (lt_of_lt_of_le (by positivity) hl)]
  exact_mod_cast p.probes_lower z

end Parameters

end Mott.Wind.Scale
