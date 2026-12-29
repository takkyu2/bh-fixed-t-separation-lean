module

public import Sweep.Tangent

/-! # The convex comparison for an approximate solution of the adjoint equation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Chain
variable {T a b c : ℝ}

variable {X : Type} [Fintype X] {K : Matrix X X ℝ} {U V : X → ℝ}
variable {L : ℕ} [NeZero L] {s : X → Site L} {q : Axis → X → ℝ} {u v : Site L}


def receivedCost (K : Matrix X X ℝ) (U : X → ℝ) (y : X) :=
  ∑ x, K x y * (U x-U y)^2

def balanceAt (K : Matrix X X ℝ) (U : X → ℝ) (x : X) := U x - (Kᵀ *ᵥ U) x

theorem received_nn (h : Markov K) (f : X → ℝ) (x : X) :
    0 ≤ receivedCost K f x :=
  sum_nonneg fun _ _ => mul_nonneg (h.1 _ _) (sq_nonneg _)

theorem tangent_gap (h : Markov K) (ht : 0 ≤ T) (f : X → ℝ) (y : X) :
    receivedCost K (fun x => clipAt T (f x)) y ≤
    (Kᵀ *ᵥ (fun x => huber T (f x))) y - huber T (f y) + 2*T*|balanceAt K f y| := by
  have he : 2*clipAt T (f y)*balanceAt K f y ≤ 2*T*|balanceAt K f y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (clip_range ht _)
      zero_le_two) (abs_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl he)
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (huber_remainder ht (f y) (f x)) (h.1 x y)).trans_eq ?_
  simp only [balanceAt,mulVec,dotProduct,transpose_apply,mul_sub,sum_sub_distrib,
    mul_left_comm (K _ y) (2*clipAt T (f y)),← sum_mul,← mul_sum,h.2.2]
  ring

end Mott.Spatial
