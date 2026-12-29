module

public import Sweep.CurrentExp

/-! # A single insertion integrates to an ordinary Gibbs trace -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

variable {X : Type} [Fintype X] [DecidableEq X] {A B J P : Matrix X X ℝ} {d : ℝ}


theorem trace_single (hc : Commute P A) (J : Matrix X X ℝ) (n r : ℕ) :
    trace (P * A^r * corner 1 (triple A J ^ (n+1))) =
      ((n:ℝ)+1) * trace (P * A^(n+r) * J) := by
  induction n generalizing r with
  | zero =>
    have h : corner 1 (triple A J) = J := by ext; simp [corner,triple]
    simp [h]
  | succ n ih =>
    rw [pow_succ' (triple A J) (n+1),first_step,corner_end,mul_add,trace_add,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc P (A^r) A,← pow_succ,
      ih (r+1),trace_mul_comm (P * A^r * J),← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← (hc.pow_right (n+1)).eq,Matrix.mul_assoc P (A^(n+1)) (A^r),← pow_add,Nat.cast_succ,
      show n+(r+1) = n+1+r by omega]
    ring

theorem trace_series (P A J : Matrix X X ℝ) :
    HasSum (fun n : ℕ => (n.factorial:ℝ)⁻¹ * trace (P * A^n * J))
      (trace (P * exp A * J)) := by
  simp only [trace,diag_apply,Matrix.mul_apply,mul_sum,sum_mul]
  refine hasSum_sum fun x _ => hasSum_sum fun y _ => hasSum_sum fun z _ => ?_
  simp_rw [← mul_assoc,mul_comm _ (P x z),mul_assoc (P x z)]
  exact ((Mott.matrix_series_entry A z y).mul_right (J y x)).mul_left (P x z)

theorem single_exp (hc : Commute P A) (J : Matrix X X ℝ) :
    trace (P * corner 1 (exp (triple A J))) = trace (P * exp A * J) := by
  have h := corner_series P (triple A J) 1
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [sum_range_one,pow_zero,corner_empty 1 (by decide),mul_zero,trace_zero,sub_zero] at h
  have he (n : ℕ) :
      (((n+1).factorial:ℝ)⁻¹) * trace (P * corner 1 (triple A J ^ (n+1))) =
      (n.factorial:ℝ)⁻¹ * trace (P * A^n * J) := by
    have hh := trace_single hc J n 0
    rw [pow_zero,mul_one,add_zero] at hh
    rw [hh,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp
  simp_rw [he] at h
  exact h.unique (trace_series P A J)

end Sweep.Current
