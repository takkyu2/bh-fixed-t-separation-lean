module

public import Sweep.RidgeTrace

/-! # Three directions share a single small spatial trace error -/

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

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}

def vectorCost (s : X → Site L) (q₃ : Axis → X → ℝ) :=
  ∑ i, normCost s (q₃ i)

omit [DecidableEq X] in
theorem vector_nonneg (s : X → Site L) (q₃ : Axis → X → ℝ) : 0 ≤ vectorCost s q₃ :=
  sum_nonneg fun _ _ => norm_pos _ _

theorem small_nonneg (Q D L z : ℕ) : 0 ≤ traceSmall Q D L z := by
  unfold traceSmall traceCost balance multiplier
  positivity

theorem base_nonneg (Q D L z : ℕ) : 0 ≤ traceBase Q D L z := by
  unfold traceBase immediate multiplier
  positivity

omit [NeZero L] [DecidableEq X] in
theorem Lift.size {p : X → ℝ} (hf : Lift K q p L) (hk : Markov K) (x : X) : |q x| ≤ 1 := by
  by_contra ht
  have hh : ∑ y, K x y ≤ 0 :=
    sum_nonpos fun y _ => le_of_not_gt fun h => ht (hf x y h).1
  rw [hk.2.1] at hh
  norm_num at hh

omit [NeZero L] [DecidableEq X] in
theorem Lift.budget_bound {p : X → ℝ} (hf : Lift K q p L) (hk : Markov K) (s : X → Site L) :
    budget s (fun x => q x) ≤ Fintype.card X + normCost s q := by
  refine add_le_add ?_ le_rfl
  have ht := sum_le_sum (s := univ) fun x _ =>
    pow_le_pow_left₀ (abs_nonneg _) (hf.size hk x) 2
  simpa only [Complex.norm_real,Real.norm_eq_abs,one_pow,sum_const,nsmul_eq_mul,mul_one,
    card_univ] using ht

def travelFactor (Q : ℕ) := 198144 * (Q:ℝ)^3

omit [NeZero L] [DecidableEq X] in
theorem Cubic.journey (hs : Cubic K s q₃) (hk : Markov K) (Q : ℕ) :
    Chain.journey s q₃ Q ≤ (1+3*travelFactor Q) * Fintype.card X +
      travelFactor Q * vectorCost s q₃ := by
  have ht := sum_le_sum (s := univ) fun i _ => (hs.2 i).budget_bound hk s
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Axis,Fintype.card_fin,
    Nat.cast_ofNat] at ht
  simp only [Chain.journey,allowance,← mul_sum,travelFactor,vectorCost]
  linarith only [mul_le_mul_of_nonneg_left ht (pow_nonneg (Nat.cast_nonneg (α := ℝ) Q) 3)]

end Sweep.Chain
