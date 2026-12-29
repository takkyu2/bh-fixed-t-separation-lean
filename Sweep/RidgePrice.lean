module

public import Sweep.RidgeGateSum

/-! # A common positive budget for the open walk and the spatial test -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {q₃ : Axis → X → ℝ}

variable {k h H : ℕ} {e c B : ℝ}

def price (s : X → Site L) (q₃ : Axis → X → ℝ) (Q D : ℕ) (f : Site L → ℝ) :=
  journey s q₃ Q + ∑ x, slopeAt s D f x

omit [NeZero L] [DecidableEq X] in
theorem price_journey (s : X → Site L) (q₃ : Axis → X → ℝ) (Q D : ℕ) (f : Site L → ℝ) :
    journey s q₃ Q ≤ price s q₃ Q D f :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => slope_pos _ _ _)

omit [DecidableEq X] in
theorem price_slope (s : X → Site L) (q₃ : Axis → X → ℝ) (Q D : ℕ) (f : Site L → ℝ) :
    ∑ x, slopeAt s D f x ≤ price s q₃ Q D f :=
  le_add_of_nonneg_left (journey_pos s q₃ Q)

omit [DecidableEq X] in
theorem price_ridge (s : X → Site L) (q₃ : Axis → X → ℝ) (Q D : ℕ) (f : Site L → ℝ) :
    ∑ x, ridge s D f x ≤ price s q₃ Q D f := by
  simp only [ridge,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,price]
  exact add_le_add (journey_card _ _ _) le_rfl

omit [DecidableEq X] in
theorem price_pos (s : X → Site L) (q₃ : Axis → X → ℝ) (Q D : ℕ) (f : Site L → ℝ) :
    0 ≤ price s q₃ Q D f := (journey_pos s q₃ Q).trans (price_journey _ _ _ _ _)

omit [DecidableEq X] in
theorem Compare.price_test (hc : Compare K s b Q) (q₃ : Axis → X → ℝ) (D : ℕ)
    (f : Site L → ℝ) :
    price s q₃ Q D f ≤ journey s q₃ Q + Q * (1024001 * ((D:ℝ)+3) * testSize f) :=
  add_le_add le_rfl ((hc.2.1.sum (slope D f) (slope_pos D f)).trans
    (mul_le_mul_of_nonneg_left (slope_sum _ _) (Nat.cast_nonneg Q)))

end Sweep.Chain
