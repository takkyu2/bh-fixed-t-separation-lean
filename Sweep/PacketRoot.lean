module

public import Sweep.PacketCut

/-! # Each finite diagonal return splits into neutral rooted readings -/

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


variable {p : X → ℝ}

def reading (K : Matrix X X ℝ) (d : ℝ) (n : ℕ) (q : X → ℝ) (y : X) :=
  ∑ j ∈ range n, stages d j / (j+1) * first K q (j+1) y y

theorem cut_test (K : Matrix X X ℝ) (d : ℝ) (n : ℕ) (q v : X → ℝ) :
    (∑ x, cutPacket K d n q x * v x) = ∑ y, reading K d n (v*q) y := by
  rw [cutPacket,packet_pair]
  unfold reading
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  simp only [first,Matrix.of_apply,first_identity,rooted]
  field_simp

omit [DecidableEq X] [NeZero L] in
theorem Lift.reading_zero (hf : Lift K q p L) (hk : Markov K) (hn : n < L) (d : ℝ)
    (y : X) : reading K d n q y = 0 := by
  exact sum_eq_zero fun j hj => by
    rw [hf.first_contractible hk (lt_of_le_of_lt (mem_range.mp hj : j+1 ≤ n) hn),mul_zero]

theorem jet_size (hk : Markov K) (hq : ∀ x, |q x| ≤ 1) (n : ℕ) (x y : X) :
    |first K q n x y| ≤ n * (slow K ^ n) x y := by
  induction n generalizing x with
  | zero => simp [first,walk]
  | succ n ih =>
    rw [first_succ,Matrix.add_apply,Nat.cast_succ,pow_succ',add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Matrix.mul_apply,Matrix.mul_apply,mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      rw [abs_mul,abs_of_nonneg (hk.slow_markov.1 _ _),mul_left_comm (n:ℝ)]
      exact mul_le_mul_of_nonneg_left (ih _) (hk.slow_markov.1 _ _)
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    have hh := (hk.slow_markov.pow n).1 z y
    rw [abs_mul,abs_of_nonneg hh]
    refine mul_le_mul_of_nonneg_right ?_ hh
    rw [mark,Matrix.of_apply,abs_mul,abs_div,abs_of_nonneg (hk.1 x z),abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h₁ := mul_le_mul_of_nonneg_right (hq x) (hk.1 x z)
    simp only [slow,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.one_apply]
    split <;> linarith only [h₁]

end Sweep.Chain
