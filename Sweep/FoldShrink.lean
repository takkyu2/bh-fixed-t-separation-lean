module

public import Sweep.FoldLimit
public import Sweep.FourthChoice

/-! # Volume-normalized error in the factor of two -/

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

open Wind.Twin


def projectedCost (W v C : ℝ) :=
  W^60 * (1 + costV v C + 48018^2 * costV v C)

def shrink (Q m : ℕ) (u : Cutoffs) (v C : ℝ) :=
  4*u.W^60*(2 + 48018*(3*v)) + 8 + 2*thinTrace Q u.J u.N *
    (2*(shellCharge Q m u.R)^2 + 8*projectedCost u.W v C) + (1 + projectedCost u.W v C)

variable {v C X Y : ℝ} {A : Cutoffs}

theorem projected_nonneg (W v C : ℝ) : 0 ≤ projectedCost W v C := by
  have := costV_pos v C
  unfold projectedCost; positivity

theorem shrink_nonneg (Q m : ℕ) (u : Cutoffs) (hv : 0 ≤ v) (C : ℝ) :
    0 ≤ shrink Q m u v C := by
  have := projected_nonneg u.W v C
  have := thinTrace_pos Q u.J u.N
  unfold shrink; positivity

set_option maxHeartbeats 1400000 in
theorem shrink_bound {coef₀ : ℝ} (g : Window.Range L H Q m) (h : Y ≤ 1)
    (hh : |coef₀*((L:ℝ)^2 * X) - R| ≤
      Window.remainder L Q m H A ((L:ℝ)^2) (costV v C * ((L:ℝ)^3)^2)
        (48018 * (3*v*(L:ℝ)^3)) (48018^2 * (costV v C * ((L:ℝ)^3)^2)) + 3*Y + 1) :
    |coef₀*(X/L) - R/(L:ℝ)^3| * H ≤ shrink Q m A v C := by
  have hl := g.side
  have hp := g.pos
  have hl' := zero_lt_one.trans_le hl
  have h₁ : (H:ℝ) ≤ L := (le_self_pow₀ g.one (by decide)).trans g.space
  let P := projectedCost A.W v C
  let D := thinTrace Q A.J A.N * (2*(shellCharge Q m A.R)^2 + 8*P)
  have hd : 0 ≤ D := by
    have hp' := projected_nonneg A.W v C
    have ht := thinTrace_pos Q A.J A.N
    unfold D P
    positivity
  have he : fourthCost L A.W (costV v C * ((L:ℝ)^3)^2)
      (48018^2 * (costV v C * ((L:ℝ)^3)^2)) = P*((L:ℝ)^3)^2 := by
    unfold P projectedCost fourthCost; ring
  have ht : traceLoss L Q A.J A.N m A.R (P*((L:ℝ)^3)^2) = D*(L:ℝ)^2 := by
    unfold traceLoss D
    field_simp
  have hl₂ : 1 ≤ (L:ℝ)^2 := one_le_pow₀ hl
  have h₃ : (L:ℝ)^2 ≤ (L:ℝ)^3 := pow_le_pow_right₀ hl (by decide)
  unfold Window.remainder driftCost sharedCost at hh
  rw [he,ht] at hh
  have ha := lowCost_mono L H A.W h₃ (le_refl (48018*(3*v*(L:ℝ)^3)))
  have hb : (L:ℝ)^2*H ≤ (L:ℝ)^3 := by
    rw [pow_succ _ 2]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
  have hw : 3*Y+3 ≤ 6*(L:ℝ)^2 := by linarith only [h,hl₂]
  have hi : |coef₀*((L:ℝ)^2 * X) - R| ≤
      4*lowCost L H A.W ((L:ℝ)^3) (48018*(3*v*(L:ℝ)^3)) +
      (8+2*D)*(L:ℝ)^2 + ((L:ℝ)^3+P*((L:ℝ)^3)^2/(L:ℝ)^3)/H := by
    linarith only [hh,ha,hw]
  rw [show coef₀*(X/L) - R/(L:ℝ)^3 = (coef₀*((L:ℝ)^2 * X) - R)/(L:ℝ)^3 by field_simp,
    abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (L:ℝ)^3),div_mul_eq_mul_div,div_le_iff₀ g.volume]
  refine (mul_le_mul_of_nonneg_right hi hp.le).trans ?_
  rw [add_mul,add_mul, mul_assoc (8+2*D)]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb
    (show (0:ℝ) ≤ 8+2*D by positivity))) le_rfl).trans_eq ?_
  unfold lowCost shrink D P
  field_simp
  ring

end Mott.Wind.Scale
