module

public import Sweep.CurrentOrigin

/-! # A one-hop Gibbs trace costs at most one inverse volume per label and edge -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


def branch (v g : ℝ) (j : Label L) (a b : Site L) :=
  ∑ x : Config L, if x j = a then projected H₀ v g (Function.update x j b) x else 0

theorem image_diag (v g : ℝ) (j : Label L) (a b : Site L) :
    (∑ x : Config L, if x j = a then
      projected H₀ v g (Function.update x j b) (Function.update x j b) else 0) =
      localDiag H₀ v g j b := by
  rw [localDiag,← sum_filter,← sum_filter]
  refine sum_bij' (fun x _ => Function.update x j b) (fun x _ => Function.update x j a)
    (by simp) (by simp) ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp [← (mem_filter.mp hx).2]
  · intro x hx
    simp [← (mem_filter.mp hx).2]

theorem branch_le [NeZero L] (v g : ℝ) (j : Label L) (a b : Site L) :
    branch H₀ v g j a b ≤ trace (projected H₀ v g) / ((L^3:ℕ):ℝ) := by
  have hk : 2 * branch H₀ v g j a b ≤ localDiag H₀ v g j b + localDiag H₀ v g j a := by
    rw [← image_diag H₀ v g j a b,localDiag,branch,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    split
    · exact projected_bound H₀ v g _ _
    norm_num
  rw [uniform,uniform] at hk
  linarith only [hk]

theorem insertion (v g : ℝ) (h : q none = 0) :
    trace (projected H₀ v g * insertWeight v g (fun e => q e ^ 2)) =
      ∑ e, ∑ j, v * q (some (e,j)) ^ 2 * branch H₀ v g j (src e) (dst e) := by
  rw [trace_mul_comm,trace]
  simp only [diag_apply,Matrix.mul_apply]
  have he (x : Config L) := marked_action v g (fun e => q e ^ 2) x
    (fun y => projected H₀ v g y x)
  simp_rw [he,Fintype.sum_option]
  conv_lhs => arg 2; ext x; rhs; rw [Fintype.sum_prod_type]
  simp only [h,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_add]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [branch,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [rate,advance,Option.elim_some]
  split <;> ring

end Sweep.Current
