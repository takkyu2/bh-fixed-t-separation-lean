module

public import Sweep.RidgePoint

/-! # Exact recurrence for replacing a spatial test by its initial value -/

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

def defect (K : Matrix X X ℝ) (q v : X → ℝ) (n : ℕ) (x z : X) :=
  first K (v*q) n x z - v x * first K q n x z

theorem defect_succ (K : Matrix X X ℝ) (q v : X → ℝ) (n : ℕ) (x z : X) :
    defect K q v (n+1) x z = ∑ y, slow K x y *
      (defect K q v n y z + (v y - v x) * first K q n y z) := by
  simp only [defect,first_succ,Matrix.add_apply,Matrix.mul_apply,mark,Matrix.of_apply,Pi.mul_apply,
    mul_add,mul_sum]
  rw [add_sub_add_comm,← sum_sub_distrib,← sum_sub_distrib]
  rw [show (∑ y, (v x * q x / 2 * K x y * (slow K ^ n) y z -
      v x * (q x / 2 * K x y * (slow K ^ n) y z))) = 0 from sum_eq_zero fun _ _ => by ring,
      add_zero]
  exact sum_congr rfl fun y _ => by ring

omit [NeZero L] in
theorem Lift.row_defect {p : X → ℝ} (hf : Lift K q p L) (hk : Markov K)
    (v : X → ℝ) (n : ℕ) (x : X) :
    (∑ z, |defect K q v (n+1) x z|) ≤
      ∑ y, slow K x y * ((∑ z, |defect K q v n y z|) + |v y-v x| * n) := by
  simp_rw [defect_succ K q v n x]
  refine (sum_le_sum fun z _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have hh := sum_le_sum (s := univ) fun z _ =>
    (abs_add_le (defect K q v n y z) ((v y-v x)*first K q n y z)).trans
      (add_le_add le_rfl (le_trans (abs_mul _ _).le
        (mul_le_mul_of_nonneg_left (hf.first_bound hk n y z) (abs_nonneg _))))
  simp only [sum_add_distrib,← mul_sum,(hk.slow_markov.pow n).2.1,mul_one] at hh
  simp only [abs_mul,abs_of_nonneg (hk.slow_markov.1 x y),← mul_sum]
  exact mul_le_mul_of_nonneg_left hh (hk.slow_markov.1 x y)

end Sweep.Chain
