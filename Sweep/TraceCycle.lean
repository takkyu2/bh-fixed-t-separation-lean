module

public import Sweep.CurrentSign

/-! # Schwarz inequality and cyclic rules for a projected real trace -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

variable {X : Type} [Fintype X] [DecidableEq X] {A B J P : Matrix X X ℝ} {d : ℝ}


variable (hp : Pᵀ = P) (hd : 0 < d) (he : P * P = d • P)

omit [DecidableEq X] in
include hp in
theorem commute_flip (hc : Commute P A) : Commute P Aᵀ := by
  have ht := congrArg Matrix.transpose hc.eq
  rw [transpose_mul,transpose_mul,hp] at ht
  exact ht.symm

omit [DecidableEq X] in
theorem swap_trace (hc : Commute P A) (B : Matrix X X ℝ) :
    trace (P * (A * B)) = trace (P * (B * A)) := by
  rw [← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

theorem swap_power (hc : Commute P A) (B : Matrix X X ℝ) (k : ℕ) :
    trace (P * (A * B)^k) = trace (P * (B * A)^k) := by
  cases k with
  | zero => simp
  | succ k =>
    have hu : (A*B)^k * A = A * (B*A)^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ' (A*B),pow_succ' (B*A),Matrix.mul_assoc,ih,Matrix.mul_assoc,
          Matrix.mul_assoc]
    rw [pow_succ (A*B),← Matrix.mul_assoc _ A,hu,Matrix.mul_assoc A,swap_trace hc,
      Matrix.mul_assoc _ B A,← pow_succ]

include hp hd he

omit [DecidableEq X] in
theorem projected_nonneg (A : Matrix X X ℝ) : 0 ≤ trace (P * (A * Aᵀ)) := by
  have ht := trace_product (posSemidef_self_mul_conjTranspose P)
    (posSemidef_self_mul_conjTranspose A)
  rw [conjTranspose_eq_transpose_of_trivial,conjTranspose_eq_transpose_of_trivial,hp,
    he,smul_mul_assoc,trace_smul,smul_eq_mul] at ht
  exact nonneg_of_mul_nonneg_right ht hd

omit [DecidableEq X] in
theorem trace_cs (A B : Matrix X X ℝ) :
    2 * trace (P * (A * Bᵀ)) ≤ trace (P * (A * Aᵀ)) + trace (P * (B * Bᵀ)) := by
  have h := projected_nonneg hp hd he (A-B)
  have hs : trace (P * (B * Aᵀ)) = trace (P * (A * Bᵀ)) := by
    rw [← trace_transpose,transpose_mul,transpose_mul,transpose_transpose,hp,trace_mul_comm]
  simp only [transpose_sub,sub_mul,mul_sub,trace_sub,hs] at h
  linarith only [h]

end Sweep.Current
