module

public import Sweep.TraceOrder

/-! # Bounding a positive symmetric hopping increment by its row sums -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

variable {X : Type} [Fintype X] [DecidableEq X] {A B J P : Matrix X X ℝ} {d : ℝ}


variable (hp : Pᵀ = P) (hd : 0 < d) (he : P * P = d • P)

def rows (A : Matrix X X ℝ) (x : X) := ∑ y, A x y

theorem row_order (ha : Aᵀ = A) (hn : ∀ x y, 0 ≤ A x y) :
    (diagonal (rows A) - A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
  · rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,transpose_sub,ha]
    simp
  have he : ∀ x y, A y x = A x y := fun x y => congrArg (fun M => M x y) ha
  have hd : (∑ x, ∑ y, A x y * (u x - u y)^2) =
      2 * (star u ⬝ᵥ (diagonal (rows A) - A) *ᵥ u) := by
    rw [star_trivial,sub_mulVec,dotProduct_sub]
    simp only [dotProduct,mulVec_diagonal,rows,sum_mul,mul_sum]
    simp only [mulVec,dotProduct,mul_sum]
    have h : ∑ x, ∑ y, A x y * (u y)^2 = ∑ x, ∑ y, A x y * (u x)^2 := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [he y x]
    simp only [sub_sq,mul_add,sum_add_distrib,h]
    simp only [← sum_add_distrib,mul_sub,← sum_sub_distrib]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring
  refine nonneg_of_mul_nonneg_right ?_ (by norm_num : (0:ℝ) < 2)
  rw [← hd]
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hn _ _) (sq_nonneg _)

end Sweep.Current
