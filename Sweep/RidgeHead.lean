module

public import Sweep.RidgeSpatial

/-! # Short contractible returns cost only local test oscillations -/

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

omit [DecidableEq X] [NeZero L] in
theorem Lift.first_contractible {p : X → ℝ} (hf : Lift K q p L) (hk : Markov K)
    (hn : n < L) (x : X) : first K q n x x = 0 := by
  have hh (a : ℝ) (ha : Fits p L n x x a) : a = 0 := ha.turn.resolve_right
    (not_le_of_gt (ha.1.trans_lt (Nat.cast_lt.mpr hn)))
  rw [first,Matrix.of_apply,← walk_const K q n x x]
  exact le_antisymm (hf.mono hk fun _ ha => (hh _ ha).le) (hf.mono hk fun _ ha => (hh _ ha).ge)

theorem Lift.early {p : X → ℝ} (hf : Lift K q p L) (hk : Markov K) (hs : UnitRange K s)
    (hd : L ≤ 2^D) (hn : j+1 < L) (f : Site L → ℝ) :
    |rooted K ((f ∘ s)*q) j| ≤ (j+1:ℝ) * ∑ x, ridge s D f x := by
  have ht := hf.defect_bound hk hs hd f (j+1)
  have hv : (∑ x, first K ((f ∘ s)*q) (j+1) x x) = (j+1:ℝ)*rooted K ((f ∘ s)*q) j := by
    simp only [first,Matrix.of_apply,first_identity,rooted]
    ring
  have hu (x) : first K ((f ∘ s)*q) (j+1) x x = defect K q (f ∘ s) (j+1) x x := by
    rw [defect,hf.first_contractible hk hn,mul_zero,sub_zero]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < j+1 by positivity)
  rw [← abs_of_pos (show (0:ℝ) < j+1 by positivity),← abs_mul,← hv,
    abs_of_pos (show (0:ℝ) < j+1 by positivity)]
  simp_rw [hu]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ =>
    single_le_sum (f := fun y => |defect K q (f ∘ s) (j+1) x y|)
      (fun _ _ => abs_nonneg _) (mem_univ x)).trans (ht.trans_eq ?_))
  rw [Nat.cast_succ,sq,mul_assoc]

end Sweep.Chain
