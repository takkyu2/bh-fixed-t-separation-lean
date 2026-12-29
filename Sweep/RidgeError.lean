module

public import Sweep.RidgeDefect

/-! # Total oscillation cost of a short piece by summing the first-variation recursion -/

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

omit [NeZero L] [DecidableEq X] in
theorem Markov.ends (hk : Markov K) (v : X → ℝ) :
    ∑ x, ∑ y, K x y * (v x + v y) = 2*∑ x, v x := by
  simp only [mul_add,sum_add_distrib,hk.row_eval v]
  change _ + (∑ x, (K *ᵥ v) x) = _
  rw [hk.invariant,two_mul]

theorem Lift.defect_bound {p : X → ℝ} (hf : Lift K q p L) (hk : Markov K)
    (hs : UnitRange K s) (hd : L ≤ 2^D) (f : Site L → ℝ) (n : ℕ) :
    (∑ x, ∑ z, |defect K q (f ∘ s) n x z|) ≤ (n:ℝ)^2 * ∑ x, ridge s D f x := by
  let v := f ∘ s
  let g := ridge s D f
  have hp : 0 ≤ ∑ x, g x := sum_nonneg fun _ _ => ridge_pos _ _ _ _
  have ht := hk.slow_markov
  induction n with
  | zero => simp [defect,first,walk]
  | succ n ih =>
    have hh (x y : X) : slow K x y * (|v y-v x| * n) ≤ slow K x y * (g x+g y)*n := by
      rcases (ht.1 x y).eq_or_lt with he|he
      · rw [← he,zero_mul,zero_mul,zero_mul]
      rw [← mul_assoc,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (slope_move s hd f x y (hs.lazy x y he)) he.le) (Nat.cast_nonneg n)
    refine (sum_le_sum fun x _ => hf.row_defect hk v n x).trans ?_
    simp only [mul_add,sum_add_distrib]
    have he := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hh x y
    simp only [← sum_mul,ht.ends g] at he
    have hu := ht.invariant (fun y => ∑ z, |defect K q v n y z|)
    simp only [mulVec,dotProduct] at hu
    rw [hu,Nat.cast_succ]
    unfold v g at *
    linarith only [ih,he,hp]

end Sweep.Chain
