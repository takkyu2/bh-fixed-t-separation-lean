module

public import Sweep.CurrentTilt
public import Sweep.TraceTest

/-! # The symmetric increment from tilting the oriented hops -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


theorem walk_form (L : ℕ) (v g : ℝ) :
    walk L v g = insertWeight v g (fun _ => 1) := by
  ext x y
  have h := walk_action v g x (fun z => if z = y then 1 else 0)
  simpa [insertWeight,mul_ite] using h

def fee (x : ℝ) := (Real.exp x + Real.exp (-x))/2 - 1

theorem fee_zero : fee 0 = 0 := by norm_num [fee]

theorem fee_pos (x : ℝ) : 0 ≤ fee x := by
  unfold fee
  linarith only [Real.add_one_le_exp x,Real.add_one_le_exp (-x)]

theorem increment (v g : ℝ) (h : Oriented q) :
    selfAdj (tilted v g q) - walk L v g = insertWeight v g (fee ∘ q) := by
  rw [selfAdj,tilted_flip v g h,walk_form]
  ext x y
  simp only [tilted,insertWeight,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    of_apply,mul_sum,← sum_add_distrib,← sum_sub_distrib,Function.comp_apply,Pi.neg_apply]
  refine sum_congr rfl fun e _ => ?_
  unfold fee
  split <;> ring

theorem increment_pos (hv : 0 ≤ v) (g : ℝ) (h : Oriented q) (x y : Config L) :
    0 ≤ (selfAdj (tilted v g q) - walk L v g) x y := by
  rw [increment v g h,insertWeight,of_apply]
  refine sum_nonneg fun e _ => ?_
  split
  · cases e with
    | none => simp [h.1,fee_zero]
    | some z =>
      exact mul_nonneg (by simp only [rate,Option.elim_some]; split <;> positivity) (fee_pos _)
  exact le_rfl

end Sweep.Current
