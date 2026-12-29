module

public import Sweep.CurrentLift
public import Sweep.CurrentSign

/-! # Nonpositive contribution of all pairs of distinct time positions -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

variable {X : Type} [Fintype X] [DecidableEq X] {A B J P : Matrix X X ℝ} {d : ℝ}


variable (ha : A.PosSemidef) (hj : Jᵀ = -J) (hp : Pᵀ = P)
  (hd : 0 < d) (he : P * P = d • P) (hc : Commute P A)
include ha hj hp hd he hc

theorem pair_term (r s t : ℕ) : trace (P * A^r * J * A^s * J * A^t) ≤ 0 := by
  have eq : A^t * (P * A^r * J * A^s * J) = P * A^(t+r) * J * A^s * J := by
    rw [pow_add,← Matrix.mul_assoc P]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← (hc.pow_right t).eq]
  rw [trace_mul_comm,eq]
  exact sandwich (ha.pow _) (ha.pow _) hj hp hd he (hc.pow_right _)

theorem first_term (r s n : ℕ) :
    trace (P * A^r * J * A^s * corner 1 (triple A J ^ n)) ≤ 0 := by
  induction n generalizing s with
  | zero => simp [corner_empty 1 (by decide)]
  | succ n ih =>
    rw [pow_succ' (triple A J),first_step,corner_end,mul_add,trace_add,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc (P * A^r * J) (A^s) A,← pow_succ]
    exact add_nonpos (ih _) (pair_term ha hj hp hd he hc r s n)

theorem second_term (r n : ℕ) :
    trace (P * A^r * corner 0 (triple A J ^ n)) ≤ 0 := by
  induction n generalizing r with
  | zero => simp [corner_empty 0 (by decide)]
  | succ n ih =>
    rw [pow_succ' (triple A J),second_step,mul_add,trace_add,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc P (A^r) A,← pow_succ]
    exact add_nonpos (ih _) (by simpa only [pow_zero,mul_one] using first_term ha hj hp hd he hc r 0 n)

theorem expansion_sign (n : ℕ) :
    trace (P * corner 0 (triple A J ^ n)) ≤ 0 := by
  simpa only [pow_zero,mul_one] using second_term ha hj hp hd he hc 0 n

end Sweep.Current
