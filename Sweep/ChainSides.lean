module

public import Sweep.ChainSmooth

/-! # Row and column increments of a two-sided trace kernel -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

def sideCost (K T : Matrix X X ℝ) :=
  ∑ x, ∑ y, K x y * (T x x - T y x)^2

theorem side_gradient (hk : Markov K) (hu : Uniform A w) (T : Matrix X X ℝ) :
    sideCost K (T*A) ≤ w * ∑ z, energy K (fun x => T x z) := by
  have hp (x y : X) :
      ((T*A) x x - (T*A) y x)^2 ≤ w * ∑ z, (T x z - T y z)^2 := by
    rw [Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib]
    simp only [← sub_mul]
    rw [mul_comm w]
    exact (sum_mul_sq_le_sq_mul_sq univ (fun z => T x z - T y z) (fun z => A z x)).trans
      (mul_le_mul_of_nonneg_left (hu.2 x) (sum_nonneg fun _ _ => sq_nonneg _))
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hp x y) (hk.1 x y)).trans_eq ?_
  simp only [energy,mul_left_comm (K _ _) w,← mul_sum]
  refine congrArg (w * ·) ?_
  simp only [mul_sum]
  rw [sum_comm (f := fun z x => ∑ y, K x y * (T x z - T y z)^2)]
  exact sum_congr rfl fun x _ => sum_comm

theorem diag_gradient (hk : Markov K) (T : Matrix X X ℝ) :
    energy K (fun x => T x x) ≤ 2*sideCost K T + 2*sideCost Kᵀ Tᵀ := by
  unfold sideCost
  conv_rhs => rhs; rhs; rw [sum_comm]
  simp only [energy,transpose_apply,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  linarith only [mul_nonneg (hk.1 x y) (sq_nonneg (T x x - 2*T y x + T y y))]

theorem Uniform.pos (h : Uniform A w) (y : X) : 0 ≤ w := (square_pos _).trans (h.2 y)

end Sweep.Chain
