module

public import Sweep.RidgeTravel

/-! # Combined distance and first-variation budgets on an unconditioned walk -/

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

def journey (s : X → Site L) (q : Axis → X → ℝ) (Q : ℕ) :=
  (Fintype.card X:ℝ) + 129 * ∑ i, allowance s (q i) Q

omit [DecidableEq X] in
theorem allow_nonneg (s : X → Site L) (q : X → ℝ) (Q : ℕ) : 0 ≤ allowance s q Q :=
  mul_nonneg (by positivity) (budget_pos _ _)

omit [DecidableEq X] in
theorem journey_card (s : X → Site L) (q : Axis → X → ℝ) (Q : ℕ) :
    (Fintype.card X:ℝ) ≤ journey s q Q :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => allow_nonneg _ _ _))

omit [DecidableEq X] in
theorem journey_pos (s : X → Site L) (q : Axis → X → ℝ) (Q : ℕ) :
    0 ≤ journey s q Q := (Nat.cast_nonneg _).trans (journey_card s q Q)

omit [DecidableEq X] in
theorem Compare.axis_walk (h : Compare K s b Q) (hk : Markov K)
    (q₃ : Axis → X → ℝ) (i : Axis) (hn : n ≤ window Q L) :
    cost K (q₃ i) n ≤ n * journey s q₃ Q := by
  refine (h.cost_bound hk (q₃ i) hn).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have ht := single_le_sum (f := fun j => allowance s (q₃ j) Q)
    (fun _ _ => allow_nonneg _ _ _) (mem_univ i)
  unfold journey
  linarith only [ht,allow_nonneg s (q₃ i) Q,Nat.cast_nonneg (α := ℝ) (Fintype.card X)]

theorem Compare.traverse (h : Compare K s b Q) (hk : Markov K) (hc : Cubic K s q₃)
    (hn : n ≤ window Q L) :
    (∑ x, ∑ y, (separation (s x) (s y):ℝ)^2 * (slow K ^ n) x y) ≤ n * journey s q₃ Q := by
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hc.stride hk n x y).trans ?_
  simp only [← mul_sum]
  conv_lhs => arg 2; arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  have ht := sum_le_sum (s := univ) fun i _ => h.cost_bound hk (q₃ i) hn
  rw [← mul_sum,← mul_sum] at ht
  change 3 * ∑ i, cost K (q₃ i) n ≤ _
  unfold journey
  linarith only [ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card X))]

end Sweep.Chain
