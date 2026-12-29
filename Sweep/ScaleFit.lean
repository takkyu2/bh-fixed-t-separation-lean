module

public import Sweep.ScaleRidge

/-! # The numerical restrictions of the torus comparison hold eventually -/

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

def paid (e z : ℕ) :=
  spanFactor (depth z) ≤ 2^z ∧ 8*p.sizeCut z+3 ≤ 2^z ∧
  p.comparison e z ≤ 2^z ∧ (timeCut (p.comparison e z) (depth z))^32 ≤ 2^z ∧
  freqCut (p.comparison e z) ≤ (2:ℝ)^z

theorem eventually_paid (e : ℕ) : ∀ᶠ z in atTop, p.paid e z := by
  have hq := p.comparison_poly e
  have ht : Moderate (fun z => (↑((timeCut (p.comparison e z) (depth z))^32:ℕ):ℝ)) := by
    simp only [Nat.cast_pow]
    exact Moderate.power _ (time_poly hq)
  have hs : Moderate (fun z => (spanFactor (depth z):ℝ)) := by
    unfold spanFactor
    push_cast
    exact (Moderate.const _).mul (depth_poly.add (Moderate.const _))
  have hh : Moderate (fun z => (↑(8*p.sizeCut z+3:ℕ):ℝ)) := by
    push_cast
    exact ((Moderate.const _).mul p.size_poly).add (Moderate.const _)
  exact (mild_nat hs).and ((mild_nat hh).and ((mild_nat hq).and
    ((mild_nat ht).and (freq_poly hq).eventual)))

theorem cost_pos (e z : ℕ) : 1 ≤ p.comparison e z := by
  unfold comparison routeCost width
  change 0 < _
  positivity

theorem window_small {Q : ℕ} (hq : Q ≤ L) (hL : 768 ≤ L) :
    window Q L ≤ L^12 := by
  unfold window Sweep.Chain.cutoff Sweep.Chain.clock
  calc
    _ ≤ 2*(128*(3*L^2)*L^2) := by gcongr
    _ = 768*L^4 := by ring
    _ ≤ L*L^4 := Nat.mul_le_mul_right _ hL
    _ = L^5 := (pow_succ' _ 4).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)


variable {Λ : Layout p.H} (hc : Climb Λ p.g u z L)
include hc

theorem pay (hs : p.paid e z) (hL : 768 ≤ L) :
    sizing L (p.comparison e z) (depth z) (depth z) (p.sizeCut z)
      (timeCut (p.comparison e z) (depth z)) (freqCut (p.comparison e z)) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
  have hq := p.cost_pos e z
  have hl := base_small hc
  exact ⟨(Nat.le_self_pow (by decide : 12 ≠ 0) L).trans hc.high,
    (window_small (h₃.trans hl) hL).trans hc.high,h₁.trans hl,h₂.trans hl,hq,Nat.succ_pos _,
    h₄.trans hl,freq_pos hq,h₅.trans (by exact_mod_cast hl),residual_small hq _⟩

end Parameters

end Mott.Wind.Scale
