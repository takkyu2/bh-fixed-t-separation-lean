module

public import Sweep.ParcelBudget
public import Mott.InsertPrice

/-! # The insertion price remains affordable for a moving cube and a quadratic length cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Atlas.Climb
set_option synthInstance.maxSize 512


open BoxGrid Filter
variable {g u z H L N M J a : ℕ} {ℓ : Layout H} {D ε r t δ : ℝ}
set_option exponentiation.threshold 5000
variable (h : Climb ℓ g u z L)
include h


theorem operation_price (ha : a ≤ z) :
    Operations.cost (2^(z^206)) 1 (2*a) ≤ ((2:ℝ)^(z^206))^3 := by
  let X := (2:ℝ)^(z^206)
  have hx : (z:ℝ) ≤ X := by
    simpa only [pow_one] using h.polynomial (show 1 ≤ 10000+1000*g by omega) (by decide : 2 ≤ 206)
  have hs := (Nat.cast_le.mpr ha : (a:ℝ) ≤ z).trans hx
  have hh : 10000 ≤ X := h.large.trans hx
  have h₁ : 0 ≤ X^2*(X-100) := mul_nonneg (sq_nonneg _) (by linarith)
  change Operations.cost X _ _ ≤ X^3
  rw [Operations.cost]
  push_cast
  nlinarith only [h₁,hs,hh,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1)
    (by linarith only [hh] : 1 ≤ X),mul_nonneg (by linarith only [hh] : 0 ≤ X) (by linarith only [hh] : 0 ≤ X-1)]

theorem strength_price (ha : a ≤ z) :
    (((L^3:ℕ):ℝ) / ((L^2:ℕ):ℝ))^2 * Operations.cost (2^(z^206)) 1 (2*a) ≤
      (1/(z:ℝ)^30)^2 * Fintype.card (ℓ.Index (212*u)) := by
  let X := (2:ℝ)^(z^206)
  have hx : (z:ℝ)^700 ≤ X := h.polynomial (by omega) (by decide)
  have hg : X^4 ≤ L := by
    unfold X
    rw [← pow_mul,Nat.mul_comm]
    refine le_trans ?_ (by exact_mod_cast h.low : (2:ℝ)^(z^208) ≤ L)
    exact pow_le_pow_right₀ (by norm_num)
      (scaled_height h.pos (by have := h.ten; omega) (by decide))
  have hp : 0 < (L:ℝ) := lt_of_lt_of_le zero_lt_one h.origin
  have hz := h.realpos
  rw [Nat.cast_pow,Nat.cast_pow,show (L:ℝ)^3/(L:ℝ)^2 = L by field_simp,
    div_pow,one_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (z:ℝ)^640 by positivity)
  calc
    _ ≤ (L:ℝ)^2 * X^3 * ((z:ℝ)^30)^2 * (z:ℝ)^640 := by
      gcongr
      exact h.operation_price ha
    _ = (L:ℝ)^2 * (X^3 * (z:ℝ)^700) := by ring
    _ ≤ (L:ℝ)^2 * (X^3 * X) := by unfold X at *; gcongr
    _ ≤ ((L^3:ℕ):ℝ) := by rw [← pow_succ,Nat.cast_pow,pow_succ (L:ℝ) 2]; gcongr
    _ ≤ _ := h.cost_order

end Mott.Atlas.Climb
