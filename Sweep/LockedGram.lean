module

public import Sweep.LabelReplica

/-! # Cauchy bound after averaging over every permutation of the remaining labels -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {b c C : ℝ} {i k : Label L} {w u : Label L → ℝ}
  {σ τ : Perm L} {K : Matrix (Site L) (Site L) ℝ}

theorem fixed_rename (b v : ℝ) (x y : Config L) (r : lock i) :
    fixedHeat b v i (x ∘ r.val) y = fixedHeat b v i x y := by
  rw [fixedHeat,fixedHeat,← Equiv.sum_comp (Equiv.mulRight r)]
  refine sum_congr rfl fun s _ => ?_
  exact exp_permute (rename r.val) (bulk_rename b v r.val) x (y ∘ s.val)

def rowHalf (b v : ℝ) (i : Label L) (x z : Config L) :=
  ∑ r : lock i, half L b v (x ∘ r.val) z

theorem locked_gram (b v : ℝ) (i : Label L) (x y : Config L) :
    (Fintype.card ↥(lock i) : ℝ) * fixedHeat b v i x y =
      ∑ z, rowHalf b v i x z * rowHalf b v i y z := by
  rw [← nsmul_eq_mul, ← card_univ,← sum_const]
  conv_lhs => arg 2; ext r; rw [← fixed_rename b v x y r]
  simp only [rowHalf,fixedHeat,factor_half,sum_mul]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem locked_bound (b v : ℝ) (i : Label L) (x y : Config L) :
    2*fixedHeat b v i x y ≤ fixedHeat b v i x x + fixedHeat b v i y y := by
  have hp : 0 < (Fintype.card ↥(lock i):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_left_comm _ (2:ℝ),locked_gram,locked_gram,locked_gram,mul_sum,
    ← sum_add_distrib]
  exact sum_le_sum fun z _ => by nlinarith only [sq_nonneg (rowHalf b v i x z - rowHalf b v i y z)]

theorem locked_pos (b : ℝ) (hv : 0 ≤ v) (i : Label L) (x y : Config L) :
    0 ≤ fixedHeat b v i x y :=
  sum_nonneg fun _ _ => heat_pos (cloud_off b (fun _ => hv)) _ _

theorem sum_thread (b v : ℝ) (i k : Label L) (K : Matrix (Site L) (Site L) ℝ) :
    ∑ τ : lock i, thread b (fun _ => v) τ.val k K =
      ∑ x, ∑ a, fixedHeat b v i (Function.update x k a) x * K a (x k) := by
  have h : (exp (bulk L b v))ᵀ = exp (bulk L b v) := by
    rw [← Matrix.exp_transpose,bulk_symm]
  simp only [fixedHeat,sum_mul]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext a; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  rw [← Equiv.sum_comp (Equiv.inv (lock i))]
  refine sum_congr rfl fun r _ => ?_
  unfold thread
  rw [← (rename r.val).sum_comp]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  have hx : rename r.val x ∘ (Equiv.inv (lock i) r).val = x := by
    funext j; change x (r.val ((r.val)⁻¹ j)) = x j; simp
  rw [show rename r.val x ((Equiv.inv (lock i) r).val k) = x k from congrFun hx k, hx]
  exact congrArg (· * K a (x k)) (congrArg (fun M => M (Function.update x k a) (rename r.val x)) h)

end Kernel
end Sweep
